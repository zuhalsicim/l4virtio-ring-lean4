#![forbid(unsafe_code)]

//! Zero-unsafe Rust reference validator and adversarial harness mirroring
//! `L4VirtioVerify` (`RingMath`, `DescriptorChain`, `DmaIsolation`) and
//! Kernkonzept's `kernkonzept/l4virtio` and `kernkonzept/l4_virtio-net-switch`.

/// Bit 0 (`VRING_DESC_F_NEXT`): buffer continues via the `next` field.
pub const VRING_DESC_F_NEXT: u16 = 1 << 0;
/// Bit 1 (`VRING_DESC_F_WRITE`): buffer is device-writable (otherwise device-readable).
pub const VRING_DESC_F_WRITE: u16 = 1 << 1;
/// Bit 2 (`VRING_DESC_F_INDIRECT`): buffer contains an indirect descriptor table.
pub const VRING_DESC_F_INDIRECT: u16 = 1 << 2;

/// Descriptor flags mirroring `L4virtio::Virtqueue::Desc::Flags`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DescFlags {
    pub next: bool,
    pub write: bool,
    pub indirect: bool,
}

impl DescFlags {
    #[must_use]
    pub const fn from_raw(raw: u16) -> Self {
        Self {
            next: (raw & VRING_DESC_F_NEXT) != 0,
            write: (raw & VRING_DESC_F_WRITE) != 0,
            indirect: (raw & VRING_DESC_F_INDIRECT) != 0,
        }
    }

    #[must_use]
    pub const fn to_raw(self) -> u16 {
        let mut raw = 0u16;
        if self.next {
            raw |= VRING_DESC_F_NEXT;
        }
        if self.write {
            raw |= VRING_DESC_F_WRITE;
        }
        if self.indirect {
            raw |= VRING_DESC_F_INDIRECT;
        }
        raw
    }
}

/// Snapshot of a single split-virtqueue descriptor (`L4virtio::Virtqueue::Desc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Descriptor {
    pub addr: u64,
    pub len: u32,
    pub flags: DescFlags,
    pub next: u16,
}

/// A validated descriptor paired with its in-bounds table index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedDesc {
    pub index: usize,
    pub desc: Descriptor,
}

/// Chain validation failure reasons mirroring `L4VirtioVerify.DescriptorChain.ChainError`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainError {
    HeadOutOfBounds,
    NextOutOfBounds,
    CycleDetected,
    ChainTooLong,
    IndirectUnsupported,
}

/// Split-virtqueue wrapping 16-bit ring indices mirroring `L4VirtioVerify.RingMath`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingIndices {
    pub queue_size: usize,
    pub avail_idx: u16,
    pub last_avail_idx: u16,
    pub used_idx: u16,
}

impl RingIndices {
    /// Validate power-of-two `queue_size` in `[1, 65536]`, matching `Virtqueue::setup`.
    #[must_use]
    pub const fn new(queue_size: usize) -> Option<Self> {
        if queue_size == 0 || queue_size > 65_536 || (queue_size & (queue_size - 1)) != 0 {
            return None;
        }
        Some(Self {
            queue_size,
            avail_idx: 0,
            last_avail_idx: 0,
            used_idx: 0,
        })
    }

    /// Wrapping 16-bit pending descriptor count (`avail_idx - last_avail_idx mod 2^16`).
    #[must_use]
    pub const fn pending_count(&self) -> u16 {
        self.avail_idx.wrapping_sub(self.last_avail_idx)
    }

    /// Bitwise-masked slot index matching `idx & _idx_mask` in `include/virtqueue`.
    #[must_use]
    pub const fn slot_mask(&self, idx: u16) -> usize {
        (idx as usize) & (self.queue_size - 1)
    }

    /// Modulo slot index matching `L4VirtioVerify.RingMath.slotIndex`.
    #[must_use]
    pub const fn slot_index(&self, idx: u16) -> usize {
        (idx as usize) % self.queue_size
    }

    /// Driver enqueues `count` descriptors into the available ring.
    pub fn driver_enqueue(&mut self, count: u16) {
        self.avail_idx = self.avail_idx.wrapping_add(count);
    }

    /// Host consumes one available descriptor if pending.
    pub fn host_consume_one(&mut self) -> Option<usize> {
        if self.avail_idx == self.last_avail_idx {
            return None;
        }
        let slot = self.slot_mask(self.last_avail_idx);
        self.last_avail_idx = self.last_avail_idx.wrapping_add(1);
        Some(slot)
    }

    /// Host records one completed descriptor chain in the used ring.
    pub fn host_finish_one(&mut self) -> usize {
        let slot = self.slot_mask(self.used_idx);
        self.used_idx = self.used_idx.wrapping_add(1);
        slot
    }
}

/// Bounded descriptor-chain walker mirroring `L4VirtioVerify.DescriptorChain.walkChain`.
///
/// Snapshots every descriptor once by value from untrusted guest memory, enforces
/// fuel bounded by `table.len()`, and rejects any cycle on the first repeated index.
pub fn walk_chain(table: &[Descriptor], head: u16) -> Result<Vec<ValidatedDesc>, ChainError> {
    let qsize = table.len();
    let mut fuel = qsize;
    let mut cur = usize::from(head);
    let mut visited = vec![false; qsize];
    let mut chain = Vec::new();

    loop {
        if fuel == 0 {
            return Err(ChainError::ChainTooLong);
        }
        fuel -= 1;

        let Some(&desc) = table.get(cur) else {
            return if chain.is_empty() {
                Err(ChainError::HeadOutOfBounds)
            } else {
                Err(ChainError::NextOutOfBounds)
            };
        };

        if visited[cur] {
            return Err(ChainError::CycleDetected);
        }
        visited[cur] = true;

        if desc.flags.indirect {
            return Err(ChainError::IndirectUnsupported);
        }

        chain.push(ValidatedDesc { index: cur, desc });

        if !desc.flags.next {
            return Ok(chain);
        }

        let next_idx = usize::from(desc.next);
        if next_idx >= qsize {
            return Err(ChainError::NextOutOfBounds);
        }
        cur = next_idx;
    }
}

/// A single L4Re dataspace region registered by a guest port (`Driver_mem_region_t`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DataspaceRegion {
    pub guest_base: u64,
    pub host_base: u64,
    pub size: u64,
    pub writable: bool,
}

impl DataspaceRegion {
    /// Enforce `DataspaceRegion.WellFormed`: `size > 0` and neither guest nor host
    /// end address overflows `u64` (`guest_base + size <= u64::MAX < 2^64`).
    #[must_use]
    pub const fn new(guest_base: u64, host_base: u64, size: u64, writable: bool) -> Option<Self> {
        if size == 0 {
            return None;
        }
        if guest_base.checked_add(size).is_none() || host_base.checked_add(size).is_none() {
            return None;
        }
        Some(Self {
            guest_base,
            host_base,
            size,
            writable,
        })
    }

    /// Check whether a host byte address lies strictly inside `[host_base, host_base + size)`.
    #[must_use]
    pub const fn contains_host_byte(&self, host_addr: u64) -> bool {
        host_addr >= self.host_base && (host_addr - self.host_base) < self.size
    }
}

/// Validated host virtual slice resulting from translating one descriptor buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostSlice {
    pub host_start: u64,
    pub len: u32,
}

/// Overflow-safe DMA containment check mirroring `L4VirtioVerify.DmaIsolation.checkedDmaRegion`
/// and `Driver_mem_region_t::contains`.
#[must_use]
pub const fn checked_dma_region(addr: u64, len: u32, r: &DataspaceRegion) -> bool {
    let len64 = len as u64;
    r.size > 0
        && addr >= r.guest_base
        && len64 <= r.size
        && (addr - r.guest_base) <= (r.size - len64)
}

/// Translate one guest buffer through a single dataspace region.
#[must_use]
pub const fn translate_dma(
    addr: u64,
    len: u32,
    need_write: bool,
    r: &DataspaceRegion,
) -> Option<HostSlice> {
    if checked_dma_region(addr, len, r) && (!need_write || r.writable) {
        Some(HostSlice {
            host_start: r.host_base + (addr - r.guest_base),
            len,
        })
    } else {
        None
    }
}

/// Search a client's registered dataspace list (`Driver_mem_list_t::find` + `load_desc`).
#[must_use]
pub fn translate_client_desc(d: &Descriptor, mem: &[DataspaceRegion]) -> Option<HostSlice> {
    for region in mem {
        if let Some(slice) = translate_dma(d.addr, d.len, d.flags.write, region) {
            return Some(slice);
        }
    }
    None
}

/// Translate all snapshotted descriptors in a validated chain against a client's memory list.
#[must_use]
pub fn validate_chain_dma(
    chain: &[ValidatedDesc],
    mem: &[DataspaceRegion],
) -> Option<Vec<HostSlice>> {
    let mut slices = Vec::with_capacity(chain.len());
    for entry in chain {
        slices.push(translate_client_desc(&entry.desc, mem)?);
    }
    Some(slices)
}

/// Full snapshot-once request validation pipeline mirroring `validateRequest`.
#[must_use]
pub fn validate_request(
    table: &[Descriptor],
    head: u16,
    mem: &[DataspaceRegion],
) -> Option<Vec<HostSlice>> {
    let chain = walk_chain(table, head).ok()?;
    validate_chain_dma(&chain, mem)
}

/// Check whether two host dataspace mappings are disjoint.
#[must_use]
pub const fn regions_disjoint(a: &DataspaceRegion, b: &DataspaceRegion) -> bool {
    match (
        a.host_base.checked_add(a.size),
        b.host_base.checked_add(b.size),
    ) {
        (Some(a_end), Some(b_end)) => a_end <= b.host_base || b_end <= a.host_base,
        _ => false,
    }
}

/// Check whether two clients hold mutually disjoint host dataspace lists.
#[must_use]
pub fn clients_disjoint(mem_a: &[DataspaceRegion], mem_b: &[DataspaceRegion]) -> bool {
    for r_a in mem_a {
        for r_b in mem_b {
            if !regions_disjoint(r_a, r_b) {
                return false;
            }
        }
    }
    true
}

/// Check whether every byte of `slice` lies strictly inside `region`'s host dataspace.
#[must_use]
pub const fn slice_in_host_dataspace(slice: &HostSlice, region: &DataspaceRegion) -> bool {
    let len64 = slice.len as u64;
    let Some(end) = slice.host_start.checked_add(len64) else {
        return false;
    };
    let Some(r_end) = region.host_base.checked_add(region.size) else {
        return false;
    };
    slice.host_start >= region.host_base && end <= r_end
}

/// Simulated shared guest descriptor table supporting adversarial TOCTOU mutation
/// between host snapshot validation and DMA execution.
#[derive(Clone, Debug)]
pub struct SharedGuestTable {
    descriptors: Vec<Descriptor>,
}

impl SharedGuestTable {
    #[must_use]
    pub fn new(descriptors: Vec<Descriptor>) -> Self {
        Self { descriptors }
    }

    /// Snapshot and validate a request once (host reads each descriptor once by value).
    #[must_use]
    pub fn validate_snapshot(&self, head: u16, mem: &[DataspaceRegion]) -> Option<Vec<HostSlice>> {
        validate_request(&self.descriptors, head, mem)
    }

    /// Adversarial guest concurrently overwrites descriptors in shared memory.
    pub fn guest_mutate_all(&mut self, mutated: Descriptor) {
        self.descriptors.fill(mutated);
    }

    #[must_use]
    pub fn as_slice(&self) -> &[Descriptor] {
        &self.descriptors
    }
}

/// Deterministic SplitMix64 PRNG for reproducible adversarial differential trials.
#[derive(Clone, Copy, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    pub fn next_u16(&mut self) -> u16 {
        (self.next_u64() >> 48) as u16
    }

    pub fn range_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }
}

/// Summary of a full deterministic adversarial campaign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CampaignReport {
    pub ring_wraparound_trials: usize,
    pub descriptor_chain_trials: usize,
    pub dma_overflow_trials: usize,
    pub toctou_mutation_trials: usize,
    pub cross_port_isolation_trials: usize,
    pub chains_accepted: usize,
    pub chains_rejected: usize,
    pub dma_accepted: usize,
    pub dma_rejected: usize,
}

impl CampaignReport {
    #[must_use]
    pub const fn total_trials(&self) -> usize {
        self.ring_wraparound_trials
            + self.descriptor_chain_trials
            + self.dma_overflow_trials
            + self.toctou_mutation_trials
            + self.cross_port_isolation_trials
    }
}

/// Run the full 6,000-trial deterministic adversarial campaign across all five categories.
///
/// Panics immediately if any formal invariant from `L4VirtioVerify` is violated.
#[must_use]
pub fn run_adversarial_campaign(seed: u64) -> CampaignReport {
    let mut rng = SplitMix64::new(seed);
    let mut report = CampaignReport {
        ring_wraparound_trials: 0,
        descriptor_chain_trials: 0,
        dma_overflow_trials: 0,
        toctou_mutation_trials: 0,
        cross_port_isolation_trials: 0,
        chains_accepted: 0,
        chains_rejected: 0,
        dma_accepted: 0,
        dma_rejected: 0,
    };

    // 1. 1,000 trials: 16-bit wrapping ring indices across 0xFFFF -> 0x0000
    for trial in 0..1_000 {
        let exp = (trial % 17) as u32;
        let qsize = 1usize << exp;
        let mut ring = RingIndices::new(qsize).expect("power of two in 1..=65536");

        // Bias half the trials directly across the 0xFFFF -> 0x0000 boundary
        let base = if trial % 2 == 0 {
            u16::MAX.wrapping_sub(rng.next_u16() % 32)
        } else {
            rng.next_u16()
        };
        ring.avail_idx = base;
        ring.last_avail_idx = base;
        ring.used_idx = base;

        let max_batch = (qsize.min(64)) as u16;
        let batch = (rng.next_u16() % max_batch).saturating_add(1);
        let delta = rng.next_u16();

        ring.driver_enqueue(batch);
        assert_eq!(ring.pending_count(), batch);

        // Shift invariance across wraparound
        let shifted = ring
            .avail_idx
            .wrapping_add(delta)
            .wrapping_sub(ring.last_avail_idx.wrapping_add(delta));
        assert_eq!(shifted, ring.pending_count());

        for expected_rem in (0..batch).rev() {
            let before_slot = ring.slot_mask(ring.last_avail_idx);
            assert_eq!(before_slot, ring.slot_index(ring.last_avail_idx));
            assert!(before_slot < qsize);

            let consumed_slot = ring.host_consume_one().expect("pending descriptor");
            assert_eq!(consumed_slot, before_slot);
            assert_eq!(ring.pending_count(), expected_rem);

            let after_slot = ring.slot_mask(ring.last_avail_idx);
            assert_eq!(after_slot, (before_slot + 1) % qsize);

            let used_slot = ring.host_finish_one();
            assert!(used_slot < qsize);
        }
        assert_eq!(ring.pending_count(), 0);
        assert!(ring.host_consume_one().is_none());
        report.ring_wraparound_trials += 1;
    }

    // 2. 1,500 trials: adversarial descriptor chains (loops, lassos, OOB, valid acyclic)
    for trial in 0..1_500 {
        let qsize = 1usize << ((trial % 6) + 2); // 4, 8, 16, 32, 64, 128
        let mut table = Vec::with_capacity(qsize);
        for _ in 0..qsize {
            table.push(Descriptor {
                addr: 0x1000,
                len: 64,
                flags: DescFlags::from_raw(0),
                next: 0,
            });
        }

        let mode = trial % 6;
        let head: u16 = match mode {
            // Self-loop
            0 => {
                let h = rng.range_usize(qsize) as u16;
                table[usize::from(h)].flags.next = true;
                table[usize::from(h)].next = h;
                h
            }
            // k-cycle with optional prefix ("lasso" attack)
            1 => {
                let cycle_len = (rng.range_usize(qsize - 1) + 2).min(qsize);
                for (i, desc) in table.iter_mut().enumerate().take(cycle_len) {
                    desc.flags.next = true;
                    desc.next = ((i + 1) % cycle_len) as u16;
                }
                0
            }
            // Out-of-bounds head
            2 => (qsize + rng.range_usize(128)) as u16,
            // Out-of-bounds next after a valid prefix
            3 => {
                let prefix = rng.range_usize(qsize.min(8));
                for (i, desc) in table.iter_mut().enumerate().take(prefix + 1) {
                    desc.flags.next = true;
                    desc.next = if i == prefix {
                        (qsize + rng.range_usize(64)) as u16
                    } else {
                        (i + 1) as u16
                    };
                }
                0
            }
            // Indirect flag rejection
            4 => {
                let h = rng.range_usize(qsize) as u16;
                table[usize::from(h)].flags.indirect = true;
                h
            }
            // Randomized fuzz graph (may be acyclic, cyclic, or OOB)
            _ => {
                for desc in &mut table {
                    let raw_flags = rng.next_u16() & 0x0003; // next + write
                    desc.flags = DescFlags::from_raw(raw_flags);
                    desc.next = (rng.next_u16() as usize % (qsize + 2)) as u16;
                }
                (rng.next_u16() as usize % (qsize + 2)) as u16
            }
        };

        match walk_chain(&table, head) {
            Ok(chain) => {
                // Modes 0..=4 must NEVER be accepted
                assert_eq!(mode, 5, "adversarial mode {mode} unexpectedly accepted");
                assert!(!chain.is_empty() && chain.len() <= qsize);
                let mut seen = vec![false; qsize];
                for entry in &chain {
                    assert!(entry.index < qsize);
                    assert!(!seen[entry.index], "duplicate index in accepted chain");
                    seen[entry.index] = true;
                    assert_eq!(table[entry.index], entry.desc);
                }
                report.chains_accepted += 1;
            }
            Err(err) => {
                match mode {
                    0 => assert_eq!(err, ChainError::CycleDetected),
                    1 => assert!(
                        matches!(err, ChainError::CycleDetected | ChainError::ChainTooLong),
                        "cycle produced unexpected error {err:?}"
                    ),
                    2 => assert_eq!(err, ChainError::HeadOutOfBounds),
                    3 => assert_eq!(err, ChainError::NextOutOfBounds),
                    4 => assert_eq!(err, ChainError::IndirectUnsupported),
                    _ => {}
                }
                report.chains_rejected += 1;
            }
        }
        report.descriptor_chain_trials += 1;
    }

    // 3. 1,500 trials: u64 DMA wraparound, boundary, and write-permission attacks
    for trial in 0..1_500 {
        let writable = trial % 3 != 0;
        let ds_size = ((rng.next_u32() as u64) % 0x10_0000) + 4096;
        let guest_base = (rng.next_u64() & 0x0000_FFFF_FFFF_F000).max(0x1000);
        let host_base = (rng.next_u64() & 0x0000_FFFF_FFFF_F000).max(0x1000);
        let region = DataspaceRegion::new(guest_base, host_base, ds_size, writable)
            .expect("well-formed region");

        let (addr, len, need_write, expect_accept) = match trial % 6 {
            // Explicit u64 wraparound: addr = u64::MAX - 15, len = 64
            0 => (u64::MAX - 15, 64u32, false, false),
            // Random high-address u64 wraparound
            1 => {
                let len = (rng.next_u32() % 4096).saturating_add(16);
                let addr = u64::MAX - u64::from(len / 2);
                (addr, len, false, false)
            }
            // One byte before guest_base
            2 => (guest_base - 1, 16u32, false, false),
            // One byte past end of dataspace
            3 => {
                let len = 64u32;
                let addr = guest_base + ds_size - u64::from(len) + 1;
                (addr, len, false, false)
            }
            // Valid in-bounds buffer with write requested (accepted iff writable)
            4 => {
                let len = (rng.next_u32() % 2048).saturating_add(1);
                let max_off = ds_size - u64::from(len);
                let off = rng.next_u64() % (max_off + 1);
                (guest_base + off, len, true, writable)
            }
            // Valid in-bounds read-only buffer (including exact end boundary)
            _ => {
                let len = (rng.next_u32() % 2048).saturating_add(1);
                let max_off = ds_size - u64::from(len);
                let off = if trial % 12 == 5 {
                    max_off
                } else {
                    rng.next_u64() % (max_off + 1)
                };
                (guest_base + off, len, false, true)
            }
        };

        let translated = translate_dma(addr, len, need_write, &region);
        assert_eq!(
            translated.is_some(),
            expect_accept,
            "DMA verdict mismatch at trial {trial}"
        );
        if let Some(slice) = translated {
            assert!(slice_in_host_dataspace(&slice, &region));
            assert!(addr.checked_add(u64::from(len)).is_some());
            assert!(slice.host_start.checked_add(u64::from(slice.len)).is_some());
            if need_write {
                assert!(region.writable);
            }
            report.dma_accepted += 1;
        } else {
            report.dma_rejected += 1;
        }
        report.dma_overflow_trials += 1;
    }

    // 4. 1,000 trials: TOCTOU mutation between snapshot validation and DMA execution
    for trial in 0..1_000 {
        let client_a_ds = DataspaceRegion::new(0x10_0000, 0x0000, 0x4000, true).unwrap();
        let client_b_ds = DataspaceRegion::new(0x10_0000, 0x4000, 0x4000, true).unwrap();
        assert!(regions_disjoint(&client_a_ds, &client_b_ds));

        let qsize = 16usize;
        let chain_len = (trial % 4) + 1;
        let mut descs = vec![
            Descriptor {
                addr: 0,
                len: 0,
                flags: DescFlags::from_raw(0),
                next: 0,
            };
            qsize
        ];
        for (i, slot) in descs.iter_mut().enumerate().take(chain_len) {
            let len = (rng.next_u32() % 256) + 16;
            let off = rng.next_u64() % (client_a_ds.size - u64::from(len) + 1);
            *slot = Descriptor {
                addr: client_a_ds.guest_base + off,
                len,
                flags: DescFlags {
                    next: i + 1 < chain_len,
                    write: true,
                    indirect: false,
                },
                next: (i + 1) as u16,
            };
        }

        let mut shared = SharedGuestTable::new(descs);
        let slices = shared
            .validate_snapshot(0, &[client_a_ds])
            .expect("valid pre-mutation chain");

        // Adversarial guest overwrites ALL descriptors after snapshot with malicious targets
        shared.guest_mutate_all(Descriptor {
            addr: u64::MAX - 15,
            len: 64,
            flags: DescFlags {
                next: true,
                write: true,
                indirect: false,
            },
            next: 0, // self-loop!
        });

        // Re-validating the mutated table rejects it, while the already-snapshotted
        // slices still lie strictly inside Client A and never overlap Client B.
        assert!(shared.validate_snapshot(0, &[client_a_ds]).is_none());
        for slice in &slices {
            assert!(slice_in_host_dataspace(slice, &client_a_ds));
            for off in 0..u64::from(slice.len) {
                assert!(!client_b_ds.contains_host_byte(slice.host_start + off));
            }
        }
        report.toctou_mutation_trials += 1;
    }

    // 5. 1,000 trials: cross-port disjoint-dataspace isolation in simulated host memory
    const DS_SIZE: usize = 4096;
    const SENTINEL_B: u8 = 0xB7;
    for trial in 0..1_000 {
        let mut host_ram = vec![0x00u8; DS_SIZE * 2];
        host_ram[DS_SIZE..DS_SIZE * 2].fill(SENTINEL_B);

        let mem_a = [DataspaceRegion::new(0x2000_0000, 0, DS_SIZE as u64, true).unwrap()];
        let mem_b =
            [DataspaceRegion::new(0x2000_0000, DS_SIZE as u64, DS_SIZE as u64, true).unwrap()];
        assert!(clients_disjoint(&mem_a, &mem_b));

        // Build random + adversarial descriptor table for Client A
        let qsize = 8usize;
        let mut table_a = Vec::with_capacity(qsize);
        for _ in 0..qsize {
            let pick = rng.next_u64() % 5;
            let (addr, len) = match pick {
                // Valid interior slice in Client A
                0 | 1 => {
                    let len = (rng.next_u32() % 128) + 1;
                    let off = rng.next_u64() % ((DS_SIZE as u64) - u64::from(len) + 1);
                    (mem_a[0].guest_base + off, len)
                }
                // Attempt to reach past Client A into Client B's adjacent host bytes
                2 => (mem_a[0].guest_base + DS_SIZE as u64, 64),
                // u64 wraparound attempt
                3 => (u64::MAX - 15, 64),
                // Straddling boundary across Client A -> Client B
                _ => (mem_a[0].guest_base + (DS_SIZE as u64) - 16, 64),
            };
            table_a.push(Descriptor {
                addr,
                len,
                flags: DescFlags {
                    next: rng.next_u64().is_multiple_of(3),
                    write: true,
                    indirect: false,
                },
                next: (rng.next_u16() % (qsize as u16 + 2)),
            });
        }

        let head = rng.next_u16() % (qsize as u16 + 1);
        if let Some(slices) = validate_request(&table_a, head, &mem_a) {
            let fill_byte = ((trial & 0x7F) as u8) | 0x01;
            for slice in &slices {
                assert!(slice_in_host_dataspace(slice, &mem_a[0]));
                let start = slice.host_start as usize;
                let end = start + (slice.len as usize);
                host_ram[start..end].fill(fill_byte);
            }
            report.dma_accepted += 1;
        } else {
            report.dma_rejected += 1;
        }

        // Non-interference assertion: Client B's entire host dataspace is byte-for-byte intact
        assert!(
            host_ram[DS_SIZE..DS_SIZE * 2]
                .iter()
                .all(|&b| b == SENTINEL_B),
            "cross-client memory corruption detected at trial {trial}"
        );
        report.cross_port_isolation_trials += 1;
    }

    report
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn u16_wraparound_exact_boundary() {
        let mut ring = RingIndices::new(256).unwrap();
        ring.avail_idx = 65_535;
        ring.last_avail_idx = 65_535;

        ring.driver_enqueue(5);
        assert_eq!(ring.avail_idx, 4);
        assert_eq!(ring.pending_count(), 5);

        let first = ring.host_consume_one().unwrap();
        assert_eq!(first, 255);
        assert_eq!(ring.last_avail_idx, 0);
        assert_eq!(ring.pending_count(), 4);

        let second = ring.host_consume_one().unwrap();
        assert_eq!(second, 0);
        assert_eq!(ring.pending_count(), 3);
    }

    #[test]
    fn rejects_self_loop_and_oob_next() {
        let mut table = vec![
            Descriptor {
                addr: 0x1000,
                len: 64,
                flags: DescFlags {
                    next: true,
                    write: false,
                    indirect: false,
                },
                next: 0,
            },
            Descriptor {
                addr: 0x1040,
                len: 64,
                flags: DescFlags {
                    next: true,
                    write: false,
                    indirect: false,
                },
                next: 2,
            },
        ];
        assert_eq!(walk_chain(&table, 0), Err(ChainError::CycleDetected));
        assert_eq!(walk_chain(&table, 1), Err(ChainError::NextOutOfBounds));
        assert_eq!(walk_chain(&table, 2), Err(ChainError::HeadOutOfBounds));

        // Break loop into a valid 2-descriptor chain 0 -> 1
        table[0].next = 1;
        table[1].flags.next = false;
        let chain = walk_chain(&table, 0).unwrap();
        assert_eq!(chain.len(), 2);
        assert_eq!(chain[0].index, 0);
        assert_eq!(chain[1].index, 1);
    }

    #[test]
    fn rejects_u64_dma_wraparound_and_ro_write() {
        let ro_region = DataspaceRegion::new(0x1000, 0x8000, 0x2000, false).unwrap();
        assert!(!checked_dma_region(u64::MAX - 15, 64, &ro_region));
        assert!(translate_dma(0x1000, 64, false, &ro_region).is_some());
        assert!(translate_dma(0x1000, 64, true, &ro_region).is_none());

        // Dataspace registration itself rejects wrapping guest or host ranges
        assert!(DataspaceRegion::new(u64::MAX - 15, 0x1000, 64, true).is_none());
        assert!(DataspaceRegion::new(0x1000, u64::MAX - 15, 64, true).is_none());
        assert!(DataspaceRegion::new(0x1000, 0x2000, 0, true).is_none());
    }

    #[test]
    fn full_6000_trial_adversarial_campaign_passes() {
        let report = run_adversarial_campaign(0x4C34_5649_5254_494F);
        assert_eq!(report.total_trials(), 6_000);
        assert_eq!(report.ring_wraparound_trials, 1_000);
        assert_eq!(report.descriptor_chain_trials, 1_500);
        assert_eq!(report.dma_overflow_trials, 1_500);
        assert_eq!(report.toctou_mutation_trials, 1_000);
        assert_eq!(report.cross_port_isolation_trials, 1_000);
        assert!(report.chains_rejected >= 1_250);
        assert!(report.dma_rejected >= 1_000);
    }
}

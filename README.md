# l4virtio-ring-lean4

Constructive Lean 4.36.0 proofs and a zero-unsafe Rust adversarial harness for the L4Re VirtIO split-virtqueue trust boundary.

In an L4Re VirtIO service such as Kernkonzept's virtual network switch, each guest client controls its own descriptor table and available ring inside shared dataspace memory, while the trusted host translates descriptor buffers into host virtual addresses and forwards packets across ports. This repository models that host-side boundary and proves wrapping ring safety, bounded acyclic descriptor-chain traversal, overflow-safe DMA containment, snapshot-once TOCTOU invariance, and cross-client non-interference.

## Quickstart

```bash
cd lean && lake build
lake env lean L4VirtioVerify/AxiomCheck.lean
cd ../rust-harness && cargo test
```

## Inspected Upstream L4Re Source Files

The formal model mirrors the structures, wrapping arithmetic, and dataspace bounds checks in Kernkonzept's open-source repositories:

- `kernkonzept/l4virtio/include/virtqueue`: `L4virtio::Virtqueue::Desc` (`addr`, `len`, `flags` bits `next`/`write`/`indirect`, `next`), `Avail`, `Used`, `l4_uint16_t` counters (`_avail->idx`, `_used->idx`, `_current_avail`), and power-of-two queue setup (`num & (num - 1) == 0`, `num <= 0x10000`, `_idx_mask = num - 1`).
- `kernkonzept/l4virtio/include/server/virtio`: `L4virtio::Svr::Virtqueue::next_avail()`, `consumed()`, `Bad_descriptor`, and `L4virtio::Svr::Request_processor` (`start()`, `next()`, single-read descriptor snapshotting with `cxx::access_once`, and step counter `_left`).
- `kernkonzept/l4virtio/include/server/l4virtio`: `Driver_mem_region_t` construction overflow check (`(ULLONG_MAX - size) < _drv_base`), subtraction-based `contains(base, size)` check, host address translation `_local()`, `Driver_mem_list_t::load_desc()`, and `Device_t::setup_queue()`.
- `kernkonzept/l4_virtio-net-switch/server/switch/port_l4virtio.h`, `server/switch/request_l4virtio.h`, and `server/switch/virtio_net_buffer.h`: per-port `L4virtio_port` memory lists (`mem_info()`), `Virtio_net_request`, and cross-port packet copying in `handle_request()`.

## Formal Verification Summary (Lean 4.36.0)

All 32 theorems compile under `leanprover/lean4:v4.36.0` with zero `sorryAx`, zero `Classical.choice`, and zero custom axioms, audited by `lean/L4VirtioVerify/AxiomCheck.lean`.

| Module | Theorems | Verified Properties |
| :--- | :---: | :--- |
| `L4VirtioVerify.RingMath` | 11 | Power-of-two queue size divisibility of `2^16`, equivalence of bitwise masking `idx & (queue_size - 1)` and `idx % queue_size`, slot bounds, `UInt16` shift invariance and exact pending counts across `0xFFFF -> 0x0000` wraparound, and modulo-1 slot advancement across wraparound. |
| `L4VirtioVerify.DescriptorChain` | 12 | Structural termination within `queue_size` steps, accepted chain length bounds (`1 <= len <= queue_size`), in-bounds snapshot fidelity, strict duplicate-index freedom (`Nodup`), rejection of out-of-bounds head and `next` indices, self-loop rejection, and general closed-cycle rejection. |
| `L4VirtioVerify.DmaIsolation` | 9 | Overflow-safe `checkedDmaRegion` bounds, strict rejection of `u64` wraparound (`addr + len >= 2^64` and `addr + len < addr`), host dataspace containment and write-right enforcement in `translateDma` and `translateClientDesc`, chain containment, cross-client non-interference for disjoint switch port dataspaces, and snapshot-once TOCTOU invariance. |

One subtle detail surfaced directly during formalization: `Driver_mem_region_t` rejects `(ULLONG_MAX - size) < _drv_base`, which keeps both `guestBase + size` and `hostBase + size` strictly below `2^64` (`UInt64.size`). That strict inequality guarantees that neither `addr + len` nor the translated host base address can wrap modulo `2^64`, even at the upper boundary of a dataspace. In addition, tracking visited descriptor indices alongside the `queue_size` fuel bound rejects cycles on the first repeated index rather than waiting for `_left` to reach zero.

## Zero-Unsafe Rust Reference Validator and Adversarial Harness

The `rust-harness/` crate forbids `unsafe` code at the crate and manifest level (`unsafe_code = "forbid"`), has zero external dependencies, and mirrors the Lean 4 model directly. It runs 6,000 deterministic randomized and adversarial trials (seed `0x4C3456495254494F`) across five attack classes:

- 1,000 trials testing `u16` `avail_idx`, `last_avail_idx`, and `used_idx` wraparound across `65535 -> 0` for every power-of-two queue size from `2^0` through `2^16`.
- 1,500 trials testing adversarial descriptor graphs: self-loops, multi-node cycles, out-of-bounds head and `next` indices, indirect flags, and randomized graphs.
- 1,500 trials testing `u64` DMA wraparound (`addr = u64::MAX - 15, len = 64` and randomized high-address overflows), off-by-one boundaries, and write descriptors targeting read-only dataspaces.
- 1,000 trials testing TOCTOU guest ring mutation where shared descriptors are overwritten with self-loops and wrapping addresses immediately after snapshot validation.
- 1,000 trials simulating two switch ports (`ClientA` and `ClientB`) with disjoint host dataspaces in a shared RAM buffer, verifying that Client B's dataspace remains byte-for-byte intact under every accepted or rejected Client A request.

## Reproducing Locally

Verify the Lean 4 proofs and axiom audit:

```bash
cd lean
lake build
lake env lean L4VirtioVerify/AxiomCheck.lean
```

Run formatting, lint, unit tests, and the 6,000-trial adversarial campaign in Rust:

```bash
cd rust-harness
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo run
```

## Scope and Limits

- Models the host-side split-virtqueue descriptor validation, `u16` ring index arithmetic, and `Driver_mem_region_t` DMA translation boundary in pure functional Lean 4 and safe Rust.
- Packed virtqueues (`VIRTIO_F_RING_PACKED`), indirect descriptor tables (`VIRTIO_RING_F_INDIRECT_DESC` expansion), hardware IOMMU page tables, and weak-memory barrier placement in C++ (`std::atomic_thread_fence`) are outside this formalization.

## License

MIT

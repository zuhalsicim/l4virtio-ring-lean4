/-
  L4VirtioVerify.RingMath

  Constructive formalization of VirtIO 1.x split-virtqueue 16-bit wrapping ring
  indices, mirroring `kernkonzept/l4virtio/include/virtqueue` and
  `kernkonzept/l4virtio/include/server/virtio`.

  Key upstream correspondence:
  - `_avail->idx`, `_used->idx`, `_current_avail` are `l4_uint16_t` counters
    that wrap modulo 2^16.
  - `_idx_mask = num - 1` where `num = 2^k` with `0 <= k <= 16` (`num <= 0x10000`).
  - Ring slot access uses `idx & _idx_mask`, equal to `idx % num`.
-/

namespace L4VirtioVerify.RingMath

/-- Valid split-virtqueue sizes: powers of two from `2^0 = 1` through `2^16 = 65536`. -/
def ValidQueueSize (qsize : Nat) : Prop :=
  ∃ k : Nat, k ≤ 16 ∧ qsize = 2 ^ k

/-- Wrapping 16-bit pending descriptor count: `avail_idx - last_avail_idx (mod 2^16)`. -/
def pendingCount (availIdx lastAvailIdx : UInt16) : UInt16 :=
  availIdx - lastAvailIdx

/-- Ring slot index computed by modulo reduction. -/
def slotIndex (idx : UInt16) (qsize : Nat) : Nat :=
  idx.toNat % qsize

/-- Ring slot index computed by bitwise mask, matching `idx & _idx_mask` in L4virtio. -/
def slotMask (idx : UInt16) (qsize : Nat) : Nat :=
  idx.toNat &&& (qsize - 1)

private theorem u16_eq_of_toNat_eq {a b : UInt16} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec ab =>
  cases b with | ofBitVec bb =>
  congr
  exact BitVec.eq_of_toNat_eq h

/-- Every valid power-of-two queue size is strictly positive. -/
theorem validQueueSize_pos {qsize : Nat} (hq : ValidQueueSize qsize) : 0 < qsize := by
  rcases hq with ⟨k, _, rfl⟩
  exact Nat.two_pow_pos k

/-- Every valid power-of-two queue size divides `2^16 = 65536`. -/
theorem validQueueSize_dvd_u16_size {qsize : Nat} (hq : ValidQueueSize qsize) :
    qsize ∣ 65536 := by
  rcases hq with ⟨k, hk, rfl⟩
  have hpow : 2 ^ k * 2 ^ (16 - k) = 65536 := by
    rw [← Nat.pow_add]
    have hsum : k + (16 - k) = 16 := by omega
    rw [hsum]
  exact ⟨2 ^ (16 - k), hpow.symm⟩

/-- Modulo slot index is always strictly less than `queue_size`. -/
theorem slotIndex_lt_qsize (idx : UInt16) {qsize : Nat} (hq : 0 < qsize) :
    slotIndex idx qsize < qsize :=
  Nat.mod_lt idx.toNat hq

private theorem nat_and_two_pow_sub_one_eq_mod : ∀ (k n : Nat), n &&& (2 ^ k - 1) = n % 2 ^ k
  | 0, n => by
      change Nat.bitwise and n 0 = n % 1
      rw [Nat.bitwise]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, Nat.mod_one]
  | k + 1, n => by
      have ih := nat_and_two_pow_sub_one_eq_mod k (n / 2)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hposk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpos : 2 ^ (k + 1) - 1 ≠ 0 := by omega
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
      have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
      by_cases hn : n = 0
      · subst hn
        change Nat.bitwise and 0 (2 ^ (k + 1) - 1) = 0 % 2 ^ (k + 1)
        rw [Nat.bitwise]
        simp
      · change Nat.bitwise and n (2 ^ (k + 1) - 1) = n % 2 ^ (k + 1)
        rw [Nat.bitwise]
        simp only [hn, ↓reduceIte, hpos, hdiv, hmod, decide_true, Bool.and_true]
        have hrec : Nat.bitwise and (n / 2) (2 ^ k - 1) = n / 2 % 2 ^ k := ih
        rw [hrec]
        have hdivmod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
        have hq : 2 ^ k * (n / 2 / 2 ^ k) + n / 2 % 2 ^ k = n / 2 :=
          Nat.div_add_mod (n / 2) (2 ^ k)
        have hlt : n / 2 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hbit : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hbit with hb | hb
        · simp only [hb, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hdecomp : n = (2 * 2 ^ k) * (n / 2 / 2 ^ k) + (n / 2 % 2 ^ k + n / 2 % 2 ^ k) := by
            have hmul : 2 * (2 ^ k * (n / 2 / 2 ^ k)) = (2 * 2 ^ k) * (n / 2 / 2 ^ k) :=
              (Nat.mul_assoc 2 (2 ^ k) (n / 2 / 2 ^ k)).symm
            omega
          calc
            n / 2 % 2 ^ k + n / 2 % 2 ^ k
                = (n / 2 % 2 ^ k + n / 2 % 2 ^ k) % (2 * 2 ^ k) :=
                    (Nat.mod_eq_of_lt (by omega)).symm
            _   = ((2 * 2 ^ k) * (n / 2 / 2 ^ k) + (n / 2 % 2 ^ k + n / 2 % 2 ^ k)) % (2 * 2 ^ k) :=
                    (Nat.mul_add_mod ..).symm
            _   = n % 2 ^ (k + 1) := by rw [← hdecomp, ← hpow]
        · simp only [hb, decide_true, ↓reduceIte]
          have hdecomp : n = (2 * 2 ^ k) * (n / 2 / 2 ^ k) + (n / 2 % 2 ^ k + n / 2 % 2 ^ k + 1) := by
            have hmul : 2 * (2 ^ k * (n / 2 / 2 ^ k)) = (2 * 2 ^ k) * (n / 2 / 2 ^ k) :=
              (Nat.mul_assoc 2 (2 ^ k) (n / 2 / 2 ^ k)).symm
            omega
          calc
            n / 2 % 2 ^ k + n / 2 % 2 ^ k + 1
                = (n / 2 % 2 ^ k + n / 2 % 2 ^ k + 1) % (2 * 2 ^ k) :=
                    (Nat.mod_eq_of_lt (by omega)).symm
            _   = ((2 * 2 ^ k) * (n / 2 / 2 ^ k) + (n / 2 % 2 ^ k + n / 2 % 2 ^ k + 1)) % (2 * 2 ^ k) :=
                    (Nat.mul_add_mod ..).symm
            _   = n % 2 ^ (k + 1) := by rw [← hdecomp, ← hpow]

/-- Bitwise masking `idx & (qsize - 1)` equals `idx % qsize` for power-of-two queues. -/
theorem slotMask_eq_slotIndex (idx : UInt16) {qsize : Nat} (hq : ValidQueueSize qsize) :
    slotMask idx qsize = slotIndex idx qsize := by
  rcases hq with ⟨k, _, rfl⟩
  unfold slotMask slotIndex
  exact nat_and_two_pow_sub_one_eq_mod k idx.toNat

/-- Bitwise masked slot index is always in bounds `[0, qsize)`. -/
theorem slotMask_lt_qsize (idx : UInt16) {qsize : Nat} (hq : ValidQueueSize qsize) :
    slotMask idx qsize < qsize := by
  rw [slotMask_eq_slotIndex idx hq]
  exact slotIndex_lt_qsize idx (validQueueSize_pos hq)

/-- Shifting both `avail_idx` and `last_avail_idx` by any 16-bit offset preserves
    the exact pending count, including across `0xFFFF -> 0x0000` wraparound. -/
theorem pendingCount_shift_invariant (availIdx lastAvailIdx delta : UInt16) :
    pendingCount (availIdx + delta) (lastAvailIdx + delta) =
      pendingCount availIdx lastAvailIdx := by
  unfold pendingCount
  apply u16_eq_of_toNat_eq
  have ha : availIdx.toNat < 65536 := availIdx.toBitVec.isLt
  have hl : lastAvailIdx.toNat < 65536 := lastAvailIdx.toBitVec.isLt
  have hd : delta.toNat < 65536 := delta.toBitVec.isLt
  simp only [UInt16.toNat_sub, UInt16.toNat_add]
  omega

/-- Enqueuing `k` descriptors increases the wrapping pending count by `k`. -/
theorem pendingCount_after_enqueue (availIdx lastAvailIdx k : UInt16) :
    pendingCount (availIdx + k) lastAvailIdx = pendingCount availIdx lastAvailIdx + k := by
  unfold pendingCount
  apply u16_eq_of_toNat_eq
  have ha : availIdx.toNat < 65536 := availIdx.toBitVec.isLt
  have hl : lastAvailIdx.toNat < 65536 := lastAvailIdx.toBitVec.isLt
  have hk : k.toNat < 65536 := k.toBitVec.isLt
  simp only [UInt16.toNat_sub, UInt16.toNat_add]
  omega

/-- Enqueuing `k` descriptors without overflowing 16-bit capacity increases the natural
    pending count by exactly `k.toNat`, even when `availIdx + k` wraps around `0xFFFF`. -/
theorem pendingCount_after_enqueue_toNat (availIdx lastAvailIdx k : UInt16)
    (hcap : (pendingCount availIdx lastAvailIdx).toNat + k.toNat < 65536) :
    (pendingCount (availIdx + k) lastAvailIdx).toNat =
      (pendingCount availIdx lastAvailIdx).toNat + k.toNat := by
  rw [pendingCount_after_enqueue]
  simp only [UInt16.toNat_add]
  omega

/-- Consuming one descriptor (`last_avail_idx += 1`) decrements a nonzero pending count
    by exactly 1, including when `last_avail_idx = 0xFFFF` wraps to `0x0000`. -/
theorem pendingCount_after_consume_one (availIdx lastAvailIdx : UInt16)
    (hne : availIdx ≠ lastAvailIdx) :
    (pendingCount availIdx (lastAvailIdx + 1)).toNat + 1 =
      (pendingCount availIdx lastAvailIdx).toNat := by
  unfold pendingCount
  have hneNat : availIdx.toNat ≠ lastAvailIdx.toNat := by
    intro h
    exact hne (u16_eq_of_toNat_eq h)
  have ha : availIdx.toNat < 65536 := availIdx.toBitVec.isLt
  have hl : lastAvailIdx.toNat < 65536 := lastAvailIdx.toBitVec.isLt
  have h1 : (1 : UInt16).toNat = 1 := rfl
  simp only [UInt16.toNat_sub, UInt16.toNat_add, h1]
  omega

/-- Explicit `0xFFFF -> 0x0000` wraparound boundary: when `last_avail_idx = 0xFFFF`
    and `avail_idx = n < 65535`, the pending count equals `n + 1`. -/
theorem pendingCount_wraparound_boundary (n : Nat) (hn : n < 65535) :
    (pendingCount (UInt16.ofNat n) (UInt16.ofNat 65535)).toNat = n + 1 := by
  unfold pendingCount
  have h1 : (UInt16.ofNat n).toNat = n % 65536 := by
    change n % 65536 = n % 65536
    rfl
  have h2 : (UInt16.ofNat 65535).toNat = 65535 := rfl
  simp only [UInt16.toNat_sub, h1, h2]
  omega

/-- Because `qsize = 2^k` divides `2^16 = 65536`, incrementing a `UInt16` ring index by 1
    always advances the ring slot by 1 modulo `qsize`, even across `0xFFFF -> 0x0000`. -/
theorem slotIndex_step_mod (idx : UInt16) {qsize : Nat} (hq : ValidQueueSize qsize) :
    slotIndex (idx + 1) qsize = (slotIndex idx qsize + 1) % qsize := by
  unfold slotIndex
  have hdvd : qsize ∣ 65536 := validQueueSize_dvd_u16_size hq
  have hmod : ((idx.toNat + 1) % 65536) % qsize = (idx.toNat + 1) % qsize :=
    Nat.mod_mod_of_dvd (idx.toNat + 1) hdvd
  have h1 : (1 : UInt16).toNat = 1 := rfl
  have hstep : (idx + 1).toNat = (idx.toNat + 1) % 65536 := by
    simp only [UInt16.toNat_add, h1]
  rw [hstep, hmod]
  exact (Nat.mod_add_mod idx.toNat qsize 1).symm

end L4VirtioVerify.RingMath

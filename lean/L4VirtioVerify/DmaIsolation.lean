/-
  L4VirtioVerify.DmaIsolation

  Constructive formalization of L4Re dataspace DMA bounds checking, address
  translation, snapshot-based TOCTOU immunity, and multi-client non-interference,
  mirroring:
  - `L4virtio::Svr::Driver_mem_region_t` and `Driver_mem_list_t`
    (`kernkonzept/l4virtio/include/server/l4virtio`)
  - `L4virtio_port` and `Virtio_net_request`
    (`kernkonzept/l4_virtio-net-switch/server/switch/port_l4virtio.h`,
     `server/switch/request_l4virtio.h`)
-/

import L4VirtioVerify.DescriptorChain

namespace L4VirtioVerify.DmaIsolation

open L4VirtioVerify.DescriptorChain

/-- A single L4Re dataspace region registered by a guest port (`Driver_mem_region_t`). -/
structure DataspaceRegion where
  guestBase : UInt64
  hostBase : UInt64
  size : UInt64
  writable : Bool
  deriving DecidableEq, Repr

/-- Well-formedness invariants enforced at dataspace registration (`Driver_mem_region_t` ctor):
    non-empty region, and `(ULLONG_MAX - size) >= drv_base`, i.e., both guest and host
    end addresses remain strictly below `2^64` (`UInt64.size`). -/
def DataspaceRegion.WellFormed (r : DataspaceRegion) : Prop :=
  0 < r.size.toNat ∧
  r.guestBase.toNat + r.size.toNat < UInt64.size ∧
  r.hostBase.toNat + r.size.toNat < UInt64.size

/-- Validated host virtual slice resulting from translating one descriptor buffer. -/
structure HostSlice where
  hostStart : UInt64
  len : UInt32
  deriving DecidableEq, Repr

/-- Overflow-safe DMA containment check matching `Driver_mem_region_t::contains`:
    checks `r.size > 0`, `addr >= r.guestBase`, `len <= r.size`, and
    `addr - r.guestBase <= r.size - len` in unsigned 64-bit arithmetic without
    computing a wrapping `addr + len`. -/
def checkedDmaRegion (addr : UInt64) (len : UInt32) (r : DataspaceRegion) : Bool :=
  let len64 : UInt64 := UInt64.ofNat len.toNat
  (0 < r.size) &&
  (r.guestBase ≤ addr) &&
  (len64 ≤ r.size) &&
  (addr - r.guestBase ≤ r.size - len64)

/-- Translate a guest descriptor buffer `(addr, len, needWrite)` through a single dataspace. -/
def translateDma (addr : UInt64) (len : UInt32) (needWrite : Bool)
    (r : DataspaceRegion) : Option HostSlice :=
  if checkedDmaRegion addr len r && (!needWrite || r.writable) then
    some { hostStart := r.hostBase + (addr - r.guestBase), len := len }
  else
    none

/-- Search a client's registered dataspace list (`Driver_mem_list_t::find` + `load_desc`). -/
def translateClientDesc (d : Descriptor) : List DataspaceRegion → Option HostSlice
  | [] => none
  | r :: rs =>
      match translateDma d.addr d.len d.flags.write r with
      | some s => some s
      | none => translateClientDesc d rs

/-- Translate every snapshotted descriptor in a validated chain against a client's memory list. -/
def validateChainDma : List ValidatedDesc → List DataspaceRegion → Option (List HostSlice)
  | [], _ => some []
  | e :: es, mem =>
      match translateClientDesc e.desc mem, validateChainDma es mem with
      | some s, some rest => some (s :: rest)
      | _, _ => none

/-- Complete host request validation pipeline: walk and snapshot once, then translate all buffers. -/
def validateRequest (table : List Descriptor) (head : UInt16)
    (mem : List DataspaceRegion) : Option (List HostSlice) :=
  match walkChain table head with
  | .error _ => none
  | .ok chain => validateChainDma chain mem

/-- Host byte address `a` lies inside the half-open host dataspace interval
    `[r.hostBase, r.hostBase + r.size)`. -/
def inHostDataspace (hostAddr : Nat) (r : DataspaceRegion) : Prop :=
  r.hostBase.toNat ≤ hostAddr ∧ hostAddr < r.hostBase.toNat + r.size.toNat

/-- Every byte offset `off < slice.len` of `slice` lies strictly inside `r`'s host dataspace. -/
def sliceInHostDataspace (slice : HostSlice) (r : DataspaceRegion) : Prop :=
  ∀ off : Nat, off < slice.len.toNat → inHostDataspace (slice.hostStart.toNat + off) r

/-- Two host dataspace mappings are disjoint. -/
def RegionsDisjoint (rA rB : DataspaceRegion) : Prop :=
  rA.hostBase.toNat + rA.size.toNat ≤ rB.hostBase.toNat ∨
  rB.hostBase.toNat + rB.size.toNat ≤ rA.hostBase.toNat

/-- Two switch clients hold mutually disjoint host dataspace sets. -/
def ClientsDisjoint (memA memB : List DataspaceRegion) : Prop :=
  ∀ rA ∈ memA, ∀ rB ∈ memB, RegionsDisjoint rA rB

private theorem len64_toNat_eq (len : UInt32) :
    (UInt64.ofNat len.toNat).toNat = len.toNat := by
  have hlt : len.toNat < UInt64.size := by
    have h32 : len.toNat < UInt32.size := len.toBitVec.isLt
    have hle : UInt32.size < UInt64.size := by decide
    omega
  change len.toNat % UInt64.size = len.toNat
  exact Nat.mod_eq_of_lt hlt

/-- If `checkedDmaRegion` accepts `(addr, len, r)` for a well-formed dataspace `r`,
    then `addr + len` cannot overflow `u64` and stays within `[r.guestBase, r.guestBase + r.size]`. -/
theorem checkedDmaRegion_bounds {addr : UInt64} {len : UInt32} {r : DataspaceRegion}
    (hwf : r.WellFormed) (hchk : checkedDmaRegion addr len r = true) :
    r.guestBase.toNat ≤ addr.toNat ∧
    addr.toNat + len.toNat ≤ r.guestBase.toNat + r.size.toNat ∧
    addr.toNat + len.toNat < UInt64.size := by
  unfold checkedDmaRegion at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, hge⟩, hlenLe⟩, hsubLe⟩
  have hgeNat : r.guestBase.toNat ≤ addr.toNat := UInt64.le_iff_toNat_le.mp hge
  have hlenNat : len.toNat ≤ r.size.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hlenLe
    rwa [len64_toNat_eq] at h
  have hsubNat : (addr - r.guestBase).toNat ≤ (r.size - UInt64.ofNat len.toNat).toNat :=
    UInt64.le_iff_toNat_le.mp hsubLe
  have hsubL : (addr - r.guestBase).toNat = addr.toNat - r.guestBase.toNat :=
    UInt64.toNat_sub_of_le addr r.guestBase hge
  have hsubR : (r.size - UInt64.ofNat len.toNat).toNat = r.size.toNat - len.toNat := by
    rw [UInt64.toNat_sub_of_le r.size (UInt64.ofNat len.toNat) hlenLe, len64_toNat_eq]
  rw [hsubL, hsubR] at hsubNat
  rcases hwf with ⟨_, hguestNoWrap, _⟩
  exact ⟨hgeNat, by omega, by omega⟩

/-- Any `u64` wraparound request (`addr + len >= 2^64`) is strictly rejected. -/
theorem checkedDmaRegion_rejects_wraparound {addr : UInt64} {len : UInt32} {r : DataspaceRegion}
    (hwf : r.WellFormed) (hwrap : UInt64.size ≤ addr.toNat + len.toNat) :
    checkedDmaRegion addr len r = false := by
  cases h : checkedDmaRegion addr len r with
  | false => rfl
  | true =>
      have ⟨_, _, hnoWrap⟩ := checkedDmaRegion_bounds hwf h
      omega

/-- Wrapping 64-bit overflow (`addr + len64 < addr`) is always rejected for any
    well-formed dataspace region. -/
theorem checkedDmaRegion_rejects_u64_wrap_lt {addr : UInt64} {len : UInt32} {r : DataspaceRegion}
    (hwf : r.WellFormed) (hwrap : addr + UInt64.ofNat len.toNat < addr) :
    checkedDmaRegion addr len r = false := by
  cases h : checkedDmaRegion addr len r with
  | false => rfl
  | true =>
      have ⟨_, _, hnoWrap⟩ := checkedDmaRegion_bounds hwf h
      have hlt : (addr + UInt64.ofNat len.toNat).toNat < addr.toNat :=
        UInt64.lt_iff_toNat_lt.mp hwrap
      rw [UInt64.toNat_add, len64_toNat_eq, Nat.mod_eq_of_lt hnoWrap] at hlt
      omega

/-- Soundness of single-region DMA translation: every translated byte lies strictly
    inside `[r.hostBase, r.hostBase + r.size)`, host arithmetic never overflows, and
    write descriptors require a writable dataspace. -/
theorem translateDma_sound {addr : UInt64} {len : UInt32} {needWrite : Bool}
    {r : DataspaceRegion} {slice : HostSlice}
    (hwf : r.WellFormed) (htrans : translateDma addr len needWrite r = some slice) :
    sliceInHostDataspace slice r ∧
    slice.hostStart.toNat + slice.len.toNat ≤ r.hostBase.toNat + r.size.toNat ∧
    (needWrite = true → r.writable = true) := by
  unfold translateDma at htrans
  split at htrans
  · rename_i hcond
    injection htrans with hslice
    subst hslice
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hchk, hperm⟩
    have ⟨hge, hguestEnd, _⟩ := checkedDmaRegion_bounds hwf hchk
    rcases hwf with ⟨_, _, hhostNoWrap⟩
    have hgeU : r.guestBase ≤ addr := UInt64.le_iff_toNat_le.mpr hge
    have hoff : (addr - r.guestBase).toNat = addr.toNat - r.guestBase.toNat :=
      UInt64.toNat_sub_of_le addr r.guestBase hgeU
    have hstartLt : r.hostBase.toNat + (addr.toNat - r.guestBase.toNat) < UInt64.size := by
      omega
    have hstart : (r.hostBase + (addr - r.guestBase)).toNat =
        r.hostBase.toNat + (addr.toNat - r.guestBase.toNat) := by
      rw [UInt64.toNat_add, hoff]
      exact Nat.mod_eq_of_lt hstartLt
    refine ⟨?_, ?_, ?_⟩
    · intro off hoffLt
      dsimp only at hoffLt
      unfold inHostDataspace
      simp only [hstart]
      exact ⟨by omega, by omega⟩
    · simp only [hstart]
      omega
    · intro hneed
      rcases hperm with hfalse | hw
      · rw [hneed] at hfalse; cases hfalse
      · exact hw
  · cases htrans

/-- Soundness of translating one descriptor against a client's dataspace list:
    any accepted slice maps into one of that client's own dataspaces with valid write rights. -/
theorem translateClientDesc_sound (d : Descriptor) :
    ∀ (mem : List DataspaceRegion) (slice : HostSlice),
      (∀ r ∈ mem, r.WellFormed) →
      translateClientDesc d mem = some slice →
      ∃ r ∈ mem, sliceInHostDataspace slice r ∧ (d.flags.write = true → r.writable = true)
  | [], _, _, h => by simp [translateClientDesc] at h
  | r :: rs, slice, hwf, h => by
      unfold translateClientDesc at h
      cases ht : translateDma d.addr d.len d.flags.write r with
      | some s =>
          rw [ht] at h
          injection h with hs
          subst hs
          have hrwf : r.WellFormed := hwf r (List.mem_cons_self ..)
          have ⟨hsliceIn, _, hwrite⟩ := translateDma_sound hrwf ht
          exact ⟨r, List.mem_cons_self .., hsliceIn, hwrite⟩
      | none =>
          rw [ht] at h
          have hwfRs : ∀ r' ∈ rs, r'.WellFormed := fun r' hr' =>
            hwf r' (List.mem_cons_of_mem r hr')
          rcases translateClientDesc_sound d rs slice hwfRs h with ⟨r', hr', hsliceIn, hwrite⟩
          exact ⟨r', List.mem_cons_of_mem r hr', hsliceIn, hwrite⟩

/-- Every host slice produced by `validateChainDma` lies strictly inside one of the
    owning client's registered dataspaces. -/
theorem validateChainDma_all_contained :
    ∀ (chain : List ValidatedDesc) (mem : List DataspaceRegion) (slices : List HostSlice),
      (∀ r ∈ mem, r.WellFormed) →
      validateChainDma chain mem = some slices →
      ∀ s ∈ slices, ∃ r ∈ mem, sliceInHostDataspace s r
  | [], _, slices, _, h => by
      simp only [validateChainDma, Option.some.injEq] at h
      subst h
      intro s hs
      cases hs
  | e :: es, mem, slices, hwf, h => by
      unfold validateChainDma at h
      cases h1 : translateClientDesc e.desc mem with
      | none => rw [h1] at h; cases h
      | some s =>
          rw [h1] at h
          cases h2 : validateChainDma es mem with
          | none => rw [h2] at h; cases h
          | some rest =>
              rw [h2] at h
              injection h with hslices
              subst hslices
              intro x hx
              cases hx with
              | head =>
                  rcases translateClientDesc_sound e.desc mem s hwf h1 with ⟨r, hr, hsliceIn, _⟩
                  exact ⟨r, hr, hsliceIn⟩
              | tail _ hxRest =>
                  exact validateChainDma_all_contained es mem rest hwf h2 x hxRest

/-- Single-slice non-interference: if `rA` and `rB` occupy disjoint host regions, no byte
    of a slice inside `rA` can lie in `rB`. -/
theorem cross_client_non_interference_slice {rA rB : DataspaceRegion} {slice : HostSlice}
    (hdisj : RegionsDisjoint rA rB) (hInA : sliceInHostDataspace slice rA)
    (off : Nat) (hoff : off < slice.len.toNat) :
    ¬ inHostDataspace (slice.hostStart.toNat + off) rB := by
  have ⟨ha1, ha2⟩ := hInA off hoff
  intro ⟨hb1, hb2⟩
  rcases hdisj with hle | hle <;> omega

/-- Multi-client non-interference for `l4_virtio-net-switch`:
    if Client A (`memA`) and Client B (`memB`) hold disjoint host dataspaces, then for
    ANY untrusted guest descriptor table `tableA` and head `headA`, no byte of any slice
    accepted by `validateRequest tableA headA memA` can ever alias Client B's dataspace. -/
theorem cross_client_non_interference
    (memA memB : List DataspaceRegion)
    (hwfA : ∀ r ∈ memA, r.WellFormed)
    (hdisj : ClientsDisjoint memA memB)
    (tableA : List Descriptor) (headA : UInt16)
    (slices : List HostSlice)
    (hreq : validateRequest tableA headA memA = some slices) :
    ∀ s ∈ slices, ∀ off : Nat, off < s.len.toNat →
      ∀ rB ∈ memB, ¬ inHostDataspace (s.hostStart.toNat + off) rB := by
  unfold validateRequest at hreq
  cases hwalk : walkChain tableA headA with
  | error e => rw [hwalk] at hreq; cases hreq
  | ok chain =>
      rw [hwalk] at hreq
      intro s hs off hoff rB hrB
      rcases validateChainDma_all_contained chain memA slices hwfA hreq s hs with
        ⟨rA, hrA, hsliceInA⟩
      exact cross_client_non_interference_slice (hdisj rA hrA rB hrB) hsliceInA off hoff

/-- Snapshot-once TOCTOU invariance:
    once the host validates a descriptor chain into `slices` from a one-time snapshot
    `snap` (modeling `cxx::access_once`), an adversarial guest overwriting shared ring
    memory to ANY mutated table `tableMutated` cannot alter the host DMA target addresses
    or violate Client B's dataspace isolation. -/
theorem toctou_snapshot_invariance
    (memA memB : List DataspaceRegion)
    (hwfA : ∀ r ∈ memA, r.WellFormed)
    (hdisj : ClientsDisjoint memA memB)
    (tableBefore _tableMutated : List Descriptor) (headA : UInt16)
    (snap : List ValidatedDesc) (slices : List HostSlice)
    (hwalk : walkChain tableBefore headA = .ok snap)
    (hdma : validateChainDma snap memA = some slices) :
    (∀ s ∈ slices, ∃ rA ∈ memA, sliceInHostDataspace s rA) ∧
    (∀ s ∈ slices, ∀ off : Nat, off < s.len.toNat →
      ∀ rB ∈ memB, ¬ inHostDataspace (s.hostStart.toNat + off) rB) := by
  have hreq : validateRequest tableBefore headA memA = some slices := by
    unfold validateRequest
    rw [hwalk]
    exact hdma
  refine ⟨validateChainDma_all_contained snap memA slices hwfA hdma,
          cross_client_non_interference memA memB hwfA hdisj tableBefore headA slices hreq⟩

end L4VirtioVerify.DmaIsolation

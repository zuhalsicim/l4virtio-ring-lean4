/-
  L4VirtioVerify.DescriptorChain

  Constructive formalization of bounded split-virtqueue descriptor-chain walking
  with explicit fuel (`queue_size`) and visited-index tracking, mirroring
  `L4virtio::Virtqueue::Desc` (`kernkonzept/l4virtio/include/virtqueue`) and
  `L4virtio::Svr::Request_processor` (`kernkonzept/l4virtio/include/server/virtio`).

  Trust boundary:
  - The descriptor table lives in shared guest dataspace memory and is untrusted.
  - Each descriptor is snapshotted once by value (modeling `cxx::access_once`),
    never re-read after validation.
  - Structural recursion on `fuel` guarantees termination in the Lean kernel;
    tracking visited indices rejects any cycle on the first repeated index.
-/

namespace L4VirtioVerify.DescriptorChain

/-- VirtIO descriptor flags (bits 0, 1, 2 of `L4virtio::Virtqueue::Desc::Flags`). -/
structure DescFlags where
  next : Bool
  write : Bool
  indirect : Bool
  deriving DecidableEq, Repr

/-- Value snapshot of a single split-virtqueue descriptor (`L4virtio::Virtqueue::Desc`). -/
structure Descriptor where
  addr : UInt64
  len : UInt32
  flags : DescFlags
  next : UInt16
  deriving DecidableEq, Repr

/-- A snapshotted descriptor paired with its validated table index. -/
structure ValidatedDesc where
  index : Nat
  desc : Descriptor
  deriving DecidableEq, Repr

/-- Error codes returned when rejecting a malformed or adversarial descriptor chain. -/
inductive ChainError where
  | headOutOfBounds
  | nextOutOfBounds
  | cycleDetected
  | chainTooLong
  | indirectUnsupported
  deriving DecidableEq, Repr

/-- Constructive membership check on `List Nat` (avoids classical decidability). -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

private theorem memNat_eq_false_not_mem (x : Nat) :
    ∀ (l : List Nat), memNat x l = false → x ∉ l
  | [], _, h => by cases h
  | y :: ys, h, hmem => by
      unfold memNat at h
      split at h
      · cases h
      · rename_i hne
        cases hmem with
        | head => exact absurd rfl hne
        | tail _ htail => exact memNat_eq_false_not_mem x ys h htail

/-- Bounded descriptor-chain walker structurally recursive on `fuel`. -/
def walkChainAux (table : List Descriptor) :
    Nat → Nat → List Nat → Except ChainError (List ValidatedDesc)
  | 0, _, _ => .error .chainTooLong
  | fuel + 1, cur, visited =>
      match table[cur]? with
      | none =>
          if visited.isEmpty then .error .headOutOfBounds else .error .nextOutOfBounds
      | some d =>
          if memNat cur visited then
            .error .cycleDetected
          else if d.flags.indirect then
            .error .indirectUnsupported
          else
            let entry : ValidatedDesc := { index := cur, desc := d }
            if !d.flags.next then
              .ok [entry]
            else if d.next.toNat < table.length then
              match walkChainAux table fuel d.next.toNat (cur :: visited) with
              | .error e => .error e
              | .ok rest => .ok (entry :: rest)
            else
              .error .nextOutOfBounds

/-- Top-level chain validator with fuel equal to `table.length` (`queue_size`). -/
def walkChain (table : List Descriptor) (head : UInt16) :
    Except ChainError (List ValidatedDesc) :=
  walkChainAux table table.length head.toNat []

/-- Any accepted chain produced with `fuel` steps has length at most `fuel` and at least `1`. -/
theorem walkChainAux_length_bounds (table : List Descriptor) :
    ∀ (fuel cur : Nat) (visited : List Nat) (chain : List ValidatedDesc),
      walkChainAux table fuel cur visited = .ok chain →
      1 ≤ chain.length ∧ chain.length ≤ fuel
  | 0, _, _, _, h => by simp [walkChainAux] at h
  | fuel + 1, cur, visited, chain, h => by
      unfold walkChainAux at h
      split at h
      · split at h <;> cases h
      · rename_i d hget
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · injection h with hchain
              subst hchain
              exact ⟨by simp, by simp⟩
            · split at h
              · split at h
                · cases h
                · rename_i rest hrec
                  injection h with hchain
                  subst hchain
                  have ih := walkChainAux_length_bounds table fuel d.next.toNat (cur :: visited) rest hrec
                  simp only [List.length_cons]
                  exact ⟨by omega, by omega⟩
              · cases h

/-- Any accepted chain has length between `1` and `queue_size` (`table.length`). -/
theorem walkChain_length_le_qsize (table : List Descriptor) (head : UInt16)
    (chain : List ValidatedDesc) (h : walkChain table head = .ok chain) :
    1 ≤ chain.length ∧ chain.length ≤ table.length :=
  walkChainAux_length_bounds table table.length head.toNat [] chain h

/-- Every snapshotted descriptor in an accepted chain has an in-bounds index matching `table`. -/
theorem walkChainAux_all_in_bounds (table : List Descriptor) :
    ∀ (fuel cur : Nat) (visited : List Nat) (chain : List ValidatedDesc),
      walkChainAux table fuel cur visited = .ok chain →
      ∀ e ∈ chain, e.index < table.length ∧ table[e.index]? = some e.desc
  | 0, _, _, _, h => by simp [walkChainAux] at h
  | fuel + 1, cur, visited, chain, h => by
      unfold walkChainAux at h
      split at h
      · split at h <;> cases h
      · rename_i d hget
        have hcurLt : cur < table.length := by
          cases Nat.lt_or_ge cur table.length with
          | inl hlt => exact hlt
          | inr hge =>
              have hnone : table[cur]? = none := List.getElem?_eq_none hge
              rw [hnone] at hget
              cases hget
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · injection h with hchain
              subst hchain
              intro e he
              cases he with
              | head => exact ⟨hcurLt, hget⟩
              | tail _ hmem => cases hmem
            · split at h
              · split at h
                · cases h
                · rename_i rest hrec
                  injection h with hchain
                  subst hchain
                  intro e he
                  cases he with
                  | head => exact ⟨hcurLt, hget⟩
                  | tail _ hmem =>
                      exact walkChainAux_all_in_bounds table fuel d.next.toNat (cur :: visited) rest hrec e hmem
              · cases h

/-- Top-level snapshot fidelity: every accepted descriptor comes from an in-bounds slot. -/
theorem walkChain_all_in_bounds (table : List Descriptor) (head : UInt16)
    (chain : List ValidatedDesc) (h : walkChain table head = .ok chain) :
    ∀ e ∈ chain, e.index < table.length ∧ table[e.index]? = some e.desc :=
  walkChainAux_all_in_bounds table table.length head.toNat [] chain h

/-- No descriptor emitted by `walkChainAux` reuses any index already in `visited`. -/
theorem walkChainAux_disjoint_visited (table : List Descriptor) :
    ∀ (fuel cur : Nat) (visited : List Nat) (chain : List ValidatedDesc),
      walkChainAux table fuel cur visited = .ok chain →
      ∀ e ∈ chain, e.index ∉ visited
  | 0, _, _, _, h => by simp [walkChainAux] at h
  | fuel + 1, cur, visited, chain, h => by
      unfold walkChainAux at h
      split at h
      · split at h <;> cases h
      · rename_i d hget
        split at h
        · cases h
        · rename_i hnotMemBool
          have hfalse : memNat cur visited = false := by
            cases hm : memNat cur visited with
            | false => rfl
            | true => exact absurd hm hnotMemBool
          have hcurNotMem : cur ∉ visited := memNat_eq_false_not_mem cur visited hfalse
          split at h
          · cases h
          · split at h
            · injection h with hchain
              subst hchain
              intro e he
              cases he with
              | head => exact hcurNotMem
              | tail _ hmem => cases hmem
            · split at h
              · split at h
                · cases h
                · rename_i rest hrec
                  injection h with hchain
                  subst hchain
                  intro e he
                  cases he with
                  | head => exact hcurNotMem
                  | tail _ hmem =>
                      have hnot := walkChainAux_disjoint_visited table fuel d.next.toNat (cur :: visited) rest hrec e hmem
                      intro hmemV
                      exact hnot (List.mem_cons_of_mem cur hmemV)
              · cases h

/-- Every descriptor index appearing in an accepted chain is strictly unique (cycle-free). -/
theorem walkChainAux_nodup_indices (table : List Descriptor) :
    ∀ (fuel cur : Nat) (visited : List Nat) (chain : List ValidatedDesc),
      walkChainAux table fuel cur visited = .ok chain →
      (chain.map (·.index)).Nodup
  | 0, _, _, _, h => by simp [walkChainAux] at h
  | fuel + 1, cur, visited, chain, h => by
      unfold walkChainAux at h
      split at h
      · split at h <;> cases h
      · rename_i d hget
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · injection h with hchain
              subst hchain
              simp
            · split at h
              · split at h
                · cases h
                · rename_i rest hrec
                  injection h with hchain
                  subst hchain
                  have ih := walkChainAux_nodup_indices table fuel d.next.toNat (cur :: visited) rest hrec
                  have hdisj := walkChainAux_disjoint_visited table fuel d.next.toNat (cur :: visited) rest hrec
                  rw [List.map_cons, List.nodup_cons]
                  refine ⟨?_, ih⟩
                  intro hmem
                  rw [List.mem_map] at hmem
                  rcases hmem with ⟨e, heRest, heIdx⟩
                  have hnot := hdisj e heRest
                  rw [heIdx] at hnot
                  exact hnot (List.mem_cons_self ..)
              · cases h

/-- Top-level cycle freedom: no accepted descriptor chain ever repeats a table slot. -/
theorem walkChain_nodup_indices (table : List Descriptor) (head : UInt16)
    (chain : List ValidatedDesc) (h : walkChain table head = .ok chain) :
    (chain.map (·.index)).Nodup :=
  walkChainAux_nodup_indices table table.length head.toNat [] chain h

/-- Out-of-bounds head descriptor index is rejected immediately. -/
theorem walkChain_rejects_oob_head (table : List Descriptor) (head : UInt16)
    (hnonempty : 0 < table.length) (hoob : table.length ≤ head.toNat) :
    walkChain table head = .error .headOutOfBounds := by
  unfold walkChain
  cases hlen : table.length with
  | zero => exact absurd hlen (Nat.ne_of_gt hnonempty)
  | succ f =>
      unfold walkChainAux
      have hnone : table[head.toNat]? = none := List.getElem?_eq_none hoob
      rw [hnone]
      rfl

/-- A head descriptor whose `next` index points past `table.length` is rejected. -/
theorem walkChain_rejects_oob_next (table : List Descriptor) (head : UInt16) (d : Descriptor)
    (hget : table[head.toNat]? = some d) (hind : d.flags.indirect = false)
    (hnext : d.flags.next = true) (hoob : table.length ≤ d.next.toNat) :
    walkChain table head = .error .nextOutOfBounds := by
  unfold walkChain
  have hlt : head.toNat < table.length := by
    cases Nat.lt_or_ge head.toNat table.length with
    | inl h => exact h
    | inr hge =>
        have hnone : table[head.toNat]? = none := List.getElem?_eq_none hge
        rw [hnone] at hget
        cases hget
  cases hlen : table.length with
  | zero => exact absurd hlen (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
  | succ f =>
      unfold walkChainAux
      have hnotlt : ¬ (d.next.toNat < table.length) := Nat.not_lt.mpr hoob
      rw [hget]
      simp only [memNat, Bool.false_eq_true, ↓reduceIte, hind, hnext, Bool.not_true, hnotlt]

/-- A self-loop descriptor (`d.flags.next = true` and `d.next = head`) is rejected
    with `.cycleDetected` whenever `table.length ≥ 2`. -/
theorem walkChain_rejects_self_loop (table : List Descriptor) (head : UInt16) (d : Descriptor)
    (hlen2 : 2 ≤ table.length) (hget : table[head.toNat]? = some d)
    (hind : d.flags.indirect = false) (hnext : d.flags.next = true)
    (hself : d.next = head) :
    walkChain table head = .error .cycleDetected := by
  unfold walkChain
  have hlt : head.toNat < table.length := by
    cases Nat.lt_or_ge head.toNat table.length with
    | inl h => exact h
    | inr hge =>
        have hnone : table[head.toNat]? = none := List.getElem?_eq_none hge
        rw [hnone] at hget
        cases hget
  cases hlen : table.length with
  | zero => exact absurd hlen (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hlen2))
  | succ n =>
      cases n with
      | zero =>
          have : 2 ≤ 0 + 1 := by rw [← hlen]; exact hlen2
          exact absurd this (by decide)
      | succ f =>
          unfold walkChainAux
          rw [hget]
          simp only [memNat, Bool.false_eq_true, ↓reduceIte, hind, hnext, Bool.not_true,
            hself, hlt]
          unfold walkChainAux
          rw [hget]
          simp only [memNat, ↓reduceIte]

/-- General cycle rejection: if a closed set of descriptors `S` starting from `cur`
    always has `flags.next = true` and stays inside `S`, `walkChainAux` can never
    succeed for any fuel value. -/
theorem walkChainAux_rejects_closed_cycle (table : List Descriptor) (S : Nat → Prop)
    (hclosed : ∀ i, S i → ∃ d, table[i]? = some d ∧ d.flags.next = true ∧ S d.next.toNat) :
    ∀ (fuel cur : Nat) (visited : List Nat) (chain : List ValidatedDesc),
      S cur → walkChainAux table fuel cur visited ≠ .ok chain
  | 0, _, _, _, _, h => by simp [walkChainAux] at h
  | fuel + 1, cur, visited, chain, hS, h => by
      rcases hclosed cur hS with ⟨d, hget, hnext, hSnext⟩
      unfold walkChainAux at h
      rw [hget] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [hnext, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · split at h
            · cases h
            · rename_i rest hrec
              exact walkChainAux_rejects_closed_cycle table S hclosed fuel d.next.toNat (cur :: visited) rest hSnext hrec
          · cases h

/-- Top-level general cycle rejection: no closed descriptor cycle is ever accepted. -/
theorem walkChain_rejects_any_cycle (table : List Descriptor) (head : UInt16) (S : Nat → Prop)
    (hhead : S head.toNat)
    (hclosed : ∀ i, S i → ∃ d, table[i]? = some d ∧ d.flags.next = true ∧ S d.next.toNat)
    (chain : List ValidatedDesc) :
    walkChain table head ≠ .ok chain :=
  walkChainAux_rejects_closed_cycle table S hclosed table.length head.toNat [] chain hhead

end L4VirtioVerify.DescriptorChain

/-
  L4VirtioVerify.AxiomCheck

  Prints the kernel axiom dependencies of every theorem across
  RingMath, DescriptorChain, and DmaIsolation.

  CI audits this output to confirm:
  - 0 occurrences of `sorryAx`
  - 0 occurrences of `Classical.choice`
  - 0 custom axioms
-/

import L4VirtioVerify

-- RingMath (11 theorems)
#print axioms L4VirtioVerify.RingMath.validQueueSize_pos
#print axioms L4VirtioVerify.RingMath.validQueueSize_dvd_u16_size
#print axioms L4VirtioVerify.RingMath.slotIndex_lt_qsize
#print axioms L4VirtioVerify.RingMath.slotMask_eq_slotIndex
#print axioms L4VirtioVerify.RingMath.slotMask_lt_qsize
#print axioms L4VirtioVerify.RingMath.pendingCount_shift_invariant
#print axioms L4VirtioVerify.RingMath.pendingCount_after_enqueue
#print axioms L4VirtioVerify.RingMath.pendingCount_after_enqueue_toNat
#print axioms L4VirtioVerify.RingMath.pendingCount_after_consume_one
#print axioms L4VirtioVerify.RingMath.pendingCount_wraparound_boundary
#print axioms L4VirtioVerify.RingMath.slotIndex_step_mod

-- DescriptorChain (12 theorems)
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_length_bounds
#print axioms L4VirtioVerify.DescriptorChain.walkChain_length_le_qsize
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_all_in_bounds
#print axioms L4VirtioVerify.DescriptorChain.walkChain_all_in_bounds
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_disjoint_visited
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_nodup_indices
#print axioms L4VirtioVerify.DescriptorChain.walkChain_nodup_indices
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_oob_head
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_oob_next
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_self_loop
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_rejects_closed_cycle
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_any_cycle

-- DmaIsolation (9 theorems)
#print axioms L4VirtioVerify.DmaIsolation.checkedDmaRegion_bounds
#print axioms L4VirtioVerify.DmaIsolation.checkedDmaRegion_rejects_wraparound
#print axioms L4VirtioVerify.DmaIsolation.checkedDmaRegion_rejects_u64_wrap_lt
#print axioms L4VirtioVerify.DmaIsolation.translateDma_sound
#print axioms L4VirtioVerify.DmaIsolation.translateClientDesc_sound
#print axioms L4VirtioVerify.DmaIsolation.validateChainDma_all_contained
#print axioms L4VirtioVerify.DmaIsolation.cross_client_non_interference_slice
#print axioms L4VirtioVerify.DmaIsolation.cross_client_non_interference
#print axioms L4VirtioVerify.DmaIsolation.toctou_snapshot_invariance

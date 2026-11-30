import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At857
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of857
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open BufferBounds (bounds)
private abbrev body := Kernels.candidate.surfaceBody
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 9000000

namespace At383
private def regs : List (RegName × RegName) := [("r172_lane", "r76_lane"), ("r172_maximum", "r76_maximum"), ("r172_row_values", "r76_row_values"), ("r172_total", "r76_total"), ("r172_value", "r76_value"), ("r172_weights", "r76_weights"), ("r172_z", "r76_z"), ("r76_lane", "r172_lane"), ("r76_maximum", "r172_maximum"), ("r76_row_values", "r172_row_values"), ("r76_total", "r172_total"), ("r76_value", "r172_value"), ("r76_weights", "r172_weights"), ("r76_z", "r172_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill", "candidate_vmasked_fill_6"), ("candidate_vmasked_fill_6", "candidate_vmasked_fill"), ("candidate_vsoftmax", "candidate_vsoftmax_6"), ("candidate_vsoftmax_6", "candidate_vsoftmax")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_6", "candidate_vsoftmax_6"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 857 11) (slice body 383 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 857 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 383 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At857.At857.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At383

namespace At620
private def regs : List (RegName × RegName) := [("r124_lane", "r172_lane"), ("r124_maximum", "r172_maximum"), ("r124_row_values", "r172_row_values"), ("r124_total", "r172_total"), ("r124_value", "r172_value"), ("r124_weights", "r172_weights"), ("r124_z", "r172_z"), ("r172_lane", "r124_lane"), ("r172_maximum", "r124_maximum"), ("r172_row_values", "r124_row_values"), ("r172_total", "r124_total"), ("r172_value", "r124_value"), ("r172_weights", "r124_weights"), ("r172_z", "r124_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill_3", "candidate_vmasked_fill_6"), ("candidate_vmasked_fill_6", "candidate_vmasked_fill_3"), ("candidate_vsoftmax_3", "candidate_vsoftmax_6"), ("candidate_vsoftmax_6", "candidate_vsoftmax_3")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_6", "candidate_vsoftmax_6"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 857 11) (slice body 620 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 857 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 620 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At857.At857.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At620
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of857

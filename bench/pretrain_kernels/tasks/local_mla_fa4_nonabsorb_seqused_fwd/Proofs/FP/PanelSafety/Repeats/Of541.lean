import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At541
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of541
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

namespace At778
private def regs : List (RegName × RegName) := [("r108_lane", "r156_lane"), ("r108_maximum", "r156_maximum"), ("r108_row_values", "r156_row_values"), ("r108_total", "r156_total"), ("r108_value", "r156_value"), ("r108_weights", "r156_weights"), ("r108_z", "r156_z"), ("r156_lane", "r108_lane"), ("r156_maximum", "r108_maximum"), ("r156_row_values", "r108_row_values"), ("r156_total", "r108_total"), ("r156_value", "r108_value"), ("r156_weights", "r108_weights"), ("r156_z", "r108_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill_2", "candidate_vmasked_fill_5"), ("candidate_vmasked_fill_5", "candidate_vmasked_fill_2"), ("candidate_vsoftmax_2", "candidate_vsoftmax_5"), ("candidate_vsoftmax_5", "candidate_vsoftmax_2")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_2", "candidate_vsoftmax_2"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 541 11) (slice body 778 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 541 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 778 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At541.At541.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At778

namespace At1015
private def regs : List (RegName × RegName) := [("r108_lane", "r204_lane"), ("r108_maximum", "r204_maximum"), ("r108_row_values", "r204_row_values"), ("r108_total", "r204_total"), ("r108_value", "r204_value"), ("r108_weights", "r204_weights"), ("r108_z", "r204_z"), ("r204_lane", "r108_lane"), ("r204_maximum", "r108_maximum"), ("r204_row_values", "r108_row_values"), ("r204_total", "r108_total"), ("r204_value", "r108_value"), ("r204_weights", "r108_weights"), ("r204_z", "r108_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill_2", "candidate_vmasked_fill_8"), ("candidate_vmasked_fill_8", "candidate_vmasked_fill_2"), ("candidate_vsoftmax_2", "candidate_vsoftmax_8"), ("candidate_vsoftmax_8", "candidate_vsoftmax_2")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_2", "candidate_vsoftmax_2"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 541 11) (slice body 1015 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 541 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1015 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At541.At541.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1015
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of541

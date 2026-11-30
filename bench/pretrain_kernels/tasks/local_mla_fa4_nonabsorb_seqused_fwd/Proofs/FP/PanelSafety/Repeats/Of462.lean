import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At462
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of462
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

namespace At699
private def regs : List (RegName × RegName) := [("r140_lane", "r92_lane"), ("r140_maximum", "r92_maximum"), ("r140_row_values", "r92_row_values"), ("r140_total", "r92_total"), ("r140_value", "r92_value"), ("r140_weights", "r92_weights"), ("r140_z", "r92_z"), ("r92_lane", "r140_lane"), ("r92_maximum", "r140_maximum"), ("r92_row_values", "r140_row_values"), ("r92_total", "r140_total"), ("r92_value", "r140_value"), ("r92_weights", "r140_weights"), ("r92_z", "r140_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill_1", "candidate_vmasked_fill_4"), ("candidate_vmasked_fill_4", "candidate_vmasked_fill_1"), ("candidate_vsoftmax_1", "candidate_vsoftmax_4"), ("candidate_vsoftmax_4", "candidate_vsoftmax_1")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_1", "candidate_vsoftmax_1"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 462 11) (slice body 699 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 462 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 699 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At462.At462.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At699

namespace At936
private def regs : List (RegName × RegName) := [("r188_lane", "r92_lane"), ("r188_maximum", "r92_maximum"), ("r188_row_values", "r92_row_values"), ("r188_total", "r92_total"), ("r188_value", "r92_value"), ("r188_weights", "r92_weights"), ("r188_z", "r92_z"), ("r92_lane", "r188_lane"), ("r92_maximum", "r188_maximum"), ("r92_row_values", "r188_row_values"), ("r92_total", "r188_total"), ("r92_value", "r188_value"), ("r92_weights", "r188_weights"), ("r92_z", "r188_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill_1", "candidate_vmasked_fill_7"), ("candidate_vmasked_fill_7", "candidate_vmasked_fill_1"), ("candidate_vsoftmax_1", "candidate_vsoftmax_7"), ("candidate_vsoftmax_7", "candidate_vsoftmax_1")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_1", "candidate_vsoftmax_1"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 462 11) (slice body 936 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 462 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 936 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At462.At462.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At936
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of462

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At968
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of968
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

namespace At392
private def regs : List (RegName × RegName) := [("r185_lane", "r77_lane"), ("r185_maximum", "r77_maximum"), ("r185_row_values", "r77_row_values"), ("r185_total", "r77_total"), ("r185_value", "r77_value"), ("r185_weights", "r77_weights"), ("r185_z", "r77_z"), ("r77_lane", "r185_lane"), ("r77_maximum", "r185_maximum"), ("r77_row_values", "r185_row_values"), ("r77_total", "r185_total"), ("r77_value", "r185_value"), ("r77_weights", "r185_weights"), ("r77_z", "r185_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill", "candidate_vmasked_fill_6"), ("candidate_vmasked_fill_6", "candidate_vmasked_fill"), ("candidate_vsoftmax", "candidate_vsoftmax_6"), ("candidate_vsoftmax_6", "candidate_vsoftmax")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_6", "candidate_vsoftmax_6"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 968 11) (slice body 392 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 968 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 392 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At968.At968.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At392

namespace At680
private def regs : List (RegName × RegName) := [("r131_lane", "r185_lane"), ("r131_maximum", "r185_maximum"), ("r131_row_values", "r185_row_values"), ("r131_total", "r185_total"), ("r131_value", "r185_value"), ("r131_weights", "r185_weights"), ("r131_z", "r185_z"), ("r185_lane", "r131_lane"), ("r185_maximum", "r131_maximum"), ("r185_row_values", "r131_row_values"), ("r185_total", "r131_total"), ("r185_value", "r131_value"), ("r185_weights", "r131_weights"), ("r185_z", "r131_z")]
private def regions : List (RegionName × RegionName) := [("candidate_vmasked_fill_3", "candidate_vmasked_fill_6"), ("candidate_vmasked_fill_6", "candidate_vmasked_fill_3"), ("candidate_vsoftmax_3", "candidate_vsoftmax_6"), ("candidate_vsoftmax_6", "candidate_vsoftmax_3")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vmasked_fill_6", "candidate_vsoftmax_6"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 968 11) (slice body 680 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 968 11) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 680 11) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Pointwise.At968.At968.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At680
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of968

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At535
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of535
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

namespace At823
private def regs : List (RegName × RegName) := [("r103_col", "r157_col"), ("r103_group", "r157_group"), ("r103_lane", "r157_lane"), ("r103_left", "r157_left"), ("r103_right", "r157_right"), ("r103_row", "r157_row"), ("r103_value", "r157_value"), ("r157_col", "r103_col"), ("r157_group", "r103_group"), ("r157_lane", "r103_lane"), ("r157_left", "r103_left"), ("r157_right", "r103_right"), ("r157_row", "r103_row"), ("r157_value", "r103_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_16", "candidate_vbmm_7"), ("candidate_vbmm_7", "candidate_vbmm_16"), ("candidate_vto_copy_32", "candidate_vto_copy_47"), ("candidate_vto_copy_33", "candidate_vto_copy_48"), ("candidate_vto_copy_47", "candidate_vto_copy_32"), ("candidate_vto_copy_48", "candidate_vto_copy_33")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_32", "candidate_vto_copy_33", "candidate_vbmm_7"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 535 4) (slice body 823 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 535 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 823 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At535.At535.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At823

namespace At1111
private def regs : List (RegName × RegName) := [("r103_col", "r211_col"), ("r103_group", "r211_group"), ("r103_lane", "r211_lane"), ("r103_left", "r211_left"), ("r103_right", "r211_right"), ("r103_row", "r211_row"), ("r103_value", "r211_value"), ("r211_col", "r103_col"), ("r211_group", "r103_group"), ("r211_lane", "r103_lane"), ("r211_left", "r103_left"), ("r211_right", "r103_right"), ("r211_row", "r103_row"), ("r211_value", "r103_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_25", "candidate_vbmm_7"), ("candidate_vbmm_7", "candidate_vbmm_25"), ("candidate_vto_copy_32", "candidate_vto_copy_62"), ("candidate_vto_copy_33", "candidate_vto_copy_63"), ("candidate_vto_copy_62", "candidate_vto_copy_32"), ("candidate_vto_copy_63", "candidate_vto_copy_33")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_32", "candidate_vto_copy_33", "candidate_vbmm_7"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 535 4) (slice body 1111 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 535 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1111 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At535.At535.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1111
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of535

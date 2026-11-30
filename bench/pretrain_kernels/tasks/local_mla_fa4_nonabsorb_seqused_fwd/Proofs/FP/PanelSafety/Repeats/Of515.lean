import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At515
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of515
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

namespace At752
private def regs : List (RegName × RegName) := [("r102_col", "r150_col"), ("r102_group", "r150_group"), ("r102_lane", "r150_lane"), ("r102_left", "r150_left"), ("r102_right", "r150_right"), ("r102_row", "r150_row"), ("r102_value", "r150_value"), ("r150_col", "r102_col"), ("r150_group", "r102_group"), ("r150_lane", "r102_lane"), ("r150_left", "r102_left"), ("r150_right", "r102_right"), ("r150_row", "r102_row"), ("r150_value", "r102_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_10", "candidate_vbmm_22"), ("candidate_vbmm_22", "candidate_vbmm_10"), ("candidate_vto_copy_28", "candidate_vto_copy_37"), ("candidate_vto_copy_29", "candidate_vto_copy_38"), ("candidate_vto_copy_37", "candidate_vto_copy_28"), ("candidate_vto_copy_38", "candidate_vto_copy_29")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vbmm_10"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 515 4) (slice body 752 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 515 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 752 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At515.At515.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At752

namespace At989
private def regs : List (RegName × RegName) := [("r102_col", "r198_col"), ("r102_group", "r198_group"), ("r102_lane", "r198_lane"), ("r102_left", "r198_left"), ("r102_right", "r198_right"), ("r102_row", "r198_row"), ("r102_value", "r198_value"), ("r198_col", "r102_col"), ("r198_group", "r102_group"), ("r198_lane", "r102_lane"), ("r198_left", "r102_left"), ("r198_right", "r102_right"), ("r198_row", "r102_row"), ("r198_value", "r102_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_10", "candidate_vbmm_34"), ("candidate_vbmm_34", "candidate_vbmm_10"), ("candidate_vto_copy_28", "candidate_vto_copy_46"), ("candidate_vto_copy_29", "candidate_vto_copy_47"), ("candidate_vto_copy_46", "candidate_vto_copy_28"), ("candidate_vto_copy_47", "candidate_vto_copy_29")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vbmm_10"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 515 4) (slice body 989 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 515 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 989 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At515.At515.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At989
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of515

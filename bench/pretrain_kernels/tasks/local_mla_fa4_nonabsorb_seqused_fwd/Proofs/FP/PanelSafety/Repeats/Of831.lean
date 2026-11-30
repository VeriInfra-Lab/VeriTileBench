import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At831
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of831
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

namespace At357
private def regs : List (RegName × RegName) := [("r166_col", "r70_col"), ("r166_group", "r70_group"), ("r166_lane", "r70_lane"), ("r166_left", "r70_left"), ("r166_right", "r70_right"), ("r166_row", "r70_row"), ("r166_value", "r70_value"), ("r70_col", "r166_col"), ("r70_group", "r166_group"), ("r70_lane", "r166_lane"), ("r70_left", "r166_left"), ("r70_right", "r166_right"), ("r70_row", "r166_row"), ("r70_value", "r166_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_2", "candidate_vbmm_26"), ("candidate_vbmm_26", "candidate_vbmm_2"), ("candidate_vto_copy_22", "candidate_vto_copy_40"), ("candidate_vto_copy_23", "candidate_vto_copy_41"), ("candidate_vto_copy_40", "candidate_vto_copy_22"), ("candidate_vto_copy_41", "candidate_vto_copy_23")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vbmm_26"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 831 4) (slice body 357 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 831 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 357 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At831.At831.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At357

namespace At594
private def regs : List (RegName × RegName) := [("r118_col", "r166_col"), ("r118_group", "r166_group"), ("r118_lane", "r166_lane"), ("r118_left", "r166_left"), ("r118_right", "r166_right"), ("r118_row", "r166_row"), ("r118_value", "r166_value"), ("r166_col", "r118_col"), ("r166_group", "r118_group"), ("r166_lane", "r118_lane"), ("r166_left", "r118_left"), ("r166_right", "r118_right"), ("r166_row", "r118_row"), ("r166_value", "r118_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_14", "candidate_vbmm_26"), ("candidate_vbmm_26", "candidate_vbmm_14"), ("candidate_vto_copy_31", "candidate_vto_copy_40"), ("candidate_vto_copy_32", "candidate_vto_copy_41"), ("candidate_vto_copy_40", "candidate_vto_copy_31"), ("candidate_vto_copy_41", "candidate_vto_copy_32")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vbmm_26"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 831 4) (slice body 594 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 831 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 594 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At831.At831.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At594
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of831

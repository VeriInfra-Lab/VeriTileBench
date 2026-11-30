import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At919
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of919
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

namespace At343
private def regs : List (RegName × RegName) := [("r175_col", "r67_col"), ("r175_group", "r67_group"), ("r175_lane", "r67_lane"), ("r175_left", "r67_left"), ("r175_right", "r67_right"), ("r175_row", "r67_row"), ("r175_value", "r67_value"), ("r67_col", "r175_col"), ("r67_group", "r175_group"), ("r67_lane", "r175_lane"), ("r67_left", "r175_left"), ("r67_right", "r175_right"), ("r67_row", "r175_row"), ("r67_value", "r175_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_1", "candidate_vbmm_19"), ("candidate_vbmm_19", "candidate_vbmm_1"), ("candidate_vto_copy_22", "candidate_vto_copy_52"), ("candidate_vto_copy_23", "candidate_vto_copy_53"), ("candidate_vto_copy_52", "candidate_vto_copy_22"), ("candidate_vto_copy_53", "candidate_vto_copy_23")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vbmm_19"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 919 4) (slice body 343 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 919 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 343 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At919.At919.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At343

namespace At631
private def regs : List (RegName × RegName) := [("r121_col", "r175_col"), ("r121_group", "r175_group"), ("r121_lane", "r175_lane"), ("r121_left", "r175_left"), ("r121_right", "r175_right"), ("r121_row", "r175_row"), ("r121_value", "r175_value"), ("r175_col", "r121_col"), ("r175_group", "r121_group"), ("r175_lane", "r121_lane"), ("r175_left", "r121_left"), ("r175_right", "r121_right"), ("r175_row", "r121_row"), ("r175_value", "r121_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_10", "candidate_vbmm_19"), ("candidate_vbmm_19", "candidate_vbmm_10"), ("candidate_vto_copy_37", "candidate_vto_copy_52"), ("candidate_vto_copy_38", "candidate_vto_copy_53"), ("candidate_vto_copy_52", "candidate_vto_copy_37"), ("candidate_vto_copy_53", "candidate_vto_copy_38")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vbmm_19"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 919 4) (slice body 631 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 919 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 631 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At919.At919.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At631
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of919

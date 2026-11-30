import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At873
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of873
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

namespace At399
private def regs : List (RegName × RegName) := [("r174_col", "r78_col"), ("r174_group", "r78_group"), ("r174_lane", "r78_lane"), ("r174_left", "r78_left"), ("r174_right", "r78_right"), ("r174_row", "r78_row"), ("r174_value", "r78_value"), ("r78_col", "r174_col"), ("r78_group", "r174_group"), ("r78_lane", "r174_lane"), ("r78_left", "r174_left"), ("r78_right", "r174_right"), ("r78_row", "r174_row"), ("r78_value", "r174_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_1", "candidate_vbmm_25"), ("candidate_vbmm_25", "candidate_vbmm_1"), ("candidate_vbmm_27", "candidate_vbmm_3"), ("candidate_vbmm_3", "candidate_vbmm_27"), ("candidate_vto_copy_24", "candidate_vto_copy_42"), ("candidate_vto_copy_42", "candidate_vto_copy_24")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_42", "candidate_vbmm_25", "candidate_vbmm_27"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 873 4) (slice body 399 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 873 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 399 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At873.At873.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At399

namespace At636
private def regs : List (RegName × RegName) := [("r126_col", "r174_col"), ("r126_group", "r174_group"), ("r126_lane", "r174_lane"), ("r126_left", "r174_left"), ("r126_right", "r174_right"), ("r126_row", "r174_row"), ("r126_value", "r174_value"), ("r174_col", "r126_col"), ("r174_group", "r126_group"), ("r174_lane", "r126_lane"), ("r174_left", "r126_left"), ("r174_right", "r126_right"), ("r174_row", "r126_row"), ("r174_value", "r126_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_13", "candidate_vbmm_25"), ("candidate_vbmm_15", "candidate_vbmm_27"), ("candidate_vbmm_25", "candidate_vbmm_13"), ("candidate_vbmm_27", "candidate_vbmm_15"), ("candidate_vto_copy_33", "candidate_vto_copy_42"), ("candidate_vto_copy_42", "candidate_vto_copy_33")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_42", "candidate_vbmm_25", "candidate_vbmm_27"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 873 4) (slice body 636 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 873 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 636 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At873.At873.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At636
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of873

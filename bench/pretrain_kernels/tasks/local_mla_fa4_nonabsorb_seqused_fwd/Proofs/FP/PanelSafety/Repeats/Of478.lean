import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At478
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of478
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

namespace At715
private def regs : List (RegName × RegName) := [("r142_col", "r94_col"), ("r142_group", "r94_group"), ("r142_lane", "r94_lane"), ("r142_left", "r94_left"), ("r142_right", "r94_right"), ("r142_row", "r94_row"), ("r142_value", "r94_value"), ("r94_col", "r142_col"), ("r94_group", "r142_group"), ("r94_lane", "r142_lane"), ("r94_left", "r142_left"), ("r94_right", "r142_right"), ("r94_row", "r142_row"), ("r94_value", "r142_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_17", "candidate_vbmm_5"), ("candidate_vbmm_19", "candidate_vbmm_7"), ("candidate_vbmm_5", "candidate_vbmm_17"), ("candidate_vbmm_7", "candidate_vbmm_19"), ("candidate_vto_copy_27", "candidate_vto_copy_36"), ("candidate_vto_copy_36", "candidate_vto_copy_27")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_27", "candidate_vbmm_5", "candidate_vbmm_7"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 478 4) (slice body 715 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 478 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 715 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At478.At478.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At715

namespace At952
private def regs : List (RegName × RegName) := [("r190_col", "r94_col"), ("r190_group", "r94_group"), ("r190_lane", "r94_lane"), ("r190_left", "r94_left"), ("r190_right", "r94_right"), ("r190_row", "r94_row"), ("r190_value", "r94_value"), ("r94_col", "r190_col"), ("r94_group", "r190_group"), ("r94_lane", "r190_lane"), ("r94_left", "r190_left"), ("r94_right", "r190_right"), ("r94_row", "r190_row"), ("r94_value", "r190_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_29", "candidate_vbmm_5"), ("candidate_vbmm_31", "candidate_vbmm_7"), ("candidate_vbmm_5", "candidate_vbmm_29"), ("candidate_vbmm_7", "candidate_vbmm_31"), ("candidate_vto_copy_27", "candidate_vto_copy_45"), ("candidate_vto_copy_45", "candidate_vto_copy_27")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_27", "candidate_vbmm_5", "candidate_vbmm_7"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 478 4) (slice body 952 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 478 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 952 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At478.At478.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At952
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of478

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At557
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of557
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

namespace At794
private def regs : List (RegName × RegName) := [("r110_col", "r158_col"), ("r110_group", "r158_group"), ("r110_lane", "r158_lane"), ("r110_left", "r158_left"), ("r110_right", "r158_right"), ("r110_row", "r158_row"), ("r110_value", "r158_value"), ("r158_col", "r110_col"), ("r158_group", "r110_group"), ("r158_lane", "r110_lane"), ("r158_left", "r110_left"), ("r158_right", "r110_right"), ("r158_row", "r110_row"), ("r158_value", "r110_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_11", "candidate_vbmm_23"), ("candidate_vbmm_21", "candidate_vbmm_9"), ("candidate_vbmm_23", "candidate_vbmm_11"), ("candidate_vbmm_9", "candidate_vbmm_21"), ("candidate_vto_copy_30", "candidate_vto_copy_39"), ("candidate_vto_copy_39", "candidate_vto_copy_30")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_30", "candidate_vbmm_9", "candidate_vbmm_11"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 557 4) (slice body 794 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 557 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 794 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At557.At557.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At794

namespace At1031
private def regs : List (RegName × RegName) := [("r110_col", "r206_col"), ("r110_group", "r206_group"), ("r110_lane", "r206_lane"), ("r110_left", "r206_left"), ("r110_right", "r206_right"), ("r110_row", "r206_row"), ("r110_value", "r206_value"), ("r206_col", "r110_col"), ("r206_group", "r110_group"), ("r206_lane", "r110_lane"), ("r206_left", "r110_left"), ("r206_right", "r110_right"), ("r206_row", "r110_row"), ("r206_value", "r110_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_11", "candidate_vbmm_35"), ("candidate_vbmm_33", "candidate_vbmm_9"), ("candidate_vbmm_35", "candidate_vbmm_11"), ("candidate_vbmm_9", "candidate_vbmm_33"), ("candidate_vto_copy_30", "candidate_vto_copy_48"), ("candidate_vto_copy_48", "candidate_vto_copy_30")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_30", "candidate_vbmm_9", "candidate_vbmm_11"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 557 4) (slice body 1031 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 557 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1031 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At557.At557.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1031
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of557

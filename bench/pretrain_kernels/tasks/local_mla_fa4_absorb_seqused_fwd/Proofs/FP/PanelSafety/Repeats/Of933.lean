import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At933
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of933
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
private def regs : List (RegName × RegName) := [("r178_col", "r70_col"), ("r178_lane", "r70_lane"), ("r178_left", "r70_left"), ("r178_right", "r70_right"), ("r178_row", "r70_row"), ("r178_value", "r70_value"), ("r70_col", "r178_col"), ("r70_lane", "r178_lane"), ("r70_left", "r178_left"), ("r70_right", "r178_right"), ("r70_row", "r178_row"), ("r70_value", "r178_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vmm_15", "candidate_vmm_3"), ("candidate_vmm_3", "candidate_vmm_15"), ("candidate_vto_copy_24", "candidate_vto_copy_54"), ("candidate_vto_copy_25", "candidate_vto_copy_55"), ("candidate_vto_copy_54", "candidate_vto_copy_24"), ("candidate_vto_copy_55", "candidate_vto_copy_25")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vmm_15"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 933 8) (slice body 357 8) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 933 8) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 357 8) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At933.At933.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At357

namespace At645
private def regs : List (RegName × RegName) := [("r124_col", "r178_col"), ("r124_lane", "r178_lane"), ("r124_left", "r178_left"), ("r124_right", "r178_right"), ("r124_row", "r178_row"), ("r124_value", "r178_value"), ("r178_col", "r124_col"), ("r178_lane", "r124_lane"), ("r178_left", "r124_left"), ("r178_right", "r124_right"), ("r178_row", "r124_row"), ("r178_value", "r124_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vmm_15", "candidate_vmm_9"), ("candidate_vmm_9", "candidate_vmm_15"), ("candidate_vto_copy_39", "candidate_vto_copy_54"), ("candidate_vto_copy_40", "candidate_vto_copy_55"), ("candidate_vto_copy_54", "candidate_vto_copy_39"), ("candidate_vto_copy_55", "candidate_vto_copy_40")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vmm_15"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 933 8) (slice body 645 8) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 933 8) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 645 8) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At933.At933.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At645
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of933

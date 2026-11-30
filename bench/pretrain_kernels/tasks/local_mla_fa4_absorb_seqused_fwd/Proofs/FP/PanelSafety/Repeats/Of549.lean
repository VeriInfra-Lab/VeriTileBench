import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At549
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of549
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

namespace At837
private def regs : List (RegName × RegName) := [("r106_col", "r160_col"), ("r106_lane", "r160_lane"), ("r106_left", "r160_left"), ("r106_right", "r160_right"), ("r106_row", "r160_row"), ("r106_value", "r160_value"), ("r160_col", "r106_col"), ("r160_lane", "r106_lane"), ("r160_left", "r106_left"), ("r160_right", "r106_right"), ("r160_row", "r106_row"), ("r160_value", "r106_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vmm_13", "candidate_vmm_7"), ("candidate_vmm_7", "candidate_vmm_13"), ("candidate_vto_copy_34", "candidate_vto_copy_49"), ("candidate_vto_copy_35", "candidate_vto_copy_50"), ("candidate_vto_copy_49", "candidate_vto_copy_34"), ("candidate_vto_copy_50", "candidate_vto_copy_35")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vmm_7"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 549 8) (slice body 837 8) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 549 8) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 837 8) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At549.At549.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At837

namespace At1125
private def regs : List (RegName × RegName) := [("r106_col", "r214_col"), ("r106_lane", "r214_lane"), ("r106_left", "r214_left"), ("r106_right", "r214_right"), ("r106_row", "r214_row"), ("r106_value", "r214_value"), ("r214_col", "r106_col"), ("r214_lane", "r106_lane"), ("r214_left", "r106_left"), ("r214_right", "r106_right"), ("r214_row", "r106_row"), ("r214_value", "r106_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vmm_19", "candidate_vmm_7"), ("candidate_vmm_7", "candidate_vmm_19"), ("candidate_vto_copy_34", "candidate_vto_copy_64"), ("candidate_vto_copy_35", "candidate_vto_copy_65"), ("candidate_vto_copy_64", "candidate_vto_copy_34"), ("candidate_vto_copy_65", "candidate_vto_copy_35")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vmm_7"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 549 8) (slice body 1125 8) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 549 8) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1125 8) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At549.At549.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1125
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of549

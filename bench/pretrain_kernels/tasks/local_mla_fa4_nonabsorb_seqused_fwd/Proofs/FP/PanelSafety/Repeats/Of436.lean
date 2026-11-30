import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At436
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of436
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

namespace At673
private def regs : List (RegName × RegName) := [("r134_col", "r86_col"), ("r134_group", "r86_group"), ("r134_lane", "r86_lane"), ("r134_left", "r86_left"), ("r134_right", "r86_right"), ("r134_row", "r86_row"), ("r134_value", "r86_value"), ("r86_col", "r134_col"), ("r86_group", "r134_group"), ("r86_lane", "r134_lane"), ("r86_left", "r134_left"), ("r86_right", "r134_right"), ("r86_row", "r134_row"), ("r86_value", "r134_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_18", "candidate_vbmm_6"), ("candidate_vbmm_6", "candidate_vbmm_18"), ("candidate_vto_copy_25", "candidate_vto_copy_34"), ("candidate_vto_copy_26", "candidate_vto_copy_35"), ("candidate_vto_copy_34", "candidate_vto_copy_25"), ("candidate_vto_copy_35", "candidate_vto_copy_26")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vbmm_6"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 436 4) (slice body 673 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 436 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 673 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At436.At436.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At673

namespace At910
private def regs : List (RegName × RegName) := [("r182_col", "r86_col"), ("r182_group", "r86_group"), ("r182_lane", "r86_lane"), ("r182_left", "r86_left"), ("r182_right", "r86_right"), ("r182_row", "r86_row"), ("r182_value", "r86_value"), ("r86_col", "r182_col"), ("r86_group", "r182_group"), ("r86_lane", "r182_lane"), ("r86_left", "r182_left"), ("r86_right", "r182_right"), ("r86_row", "r182_row"), ("r86_value", "r182_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_30", "candidate_vbmm_6"), ("candidate_vbmm_6", "candidate_vbmm_30"), ("candidate_vto_copy_25", "candidate_vto_copy_43"), ("candidate_vto_copy_26", "candidate_vto_copy_44"), ("candidate_vto_copy_43", "candidate_vto_copy_25"), ("candidate_vto_copy_44", "candidate_vto_copy_26")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vbmm_6"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 436 4) (slice body 910 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 436 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 910 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At436.At436.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At910
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Repeats.Of436

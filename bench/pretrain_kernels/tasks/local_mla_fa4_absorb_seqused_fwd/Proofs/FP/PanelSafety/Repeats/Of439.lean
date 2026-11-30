import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At439
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of439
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

namespace At727
private def regs : List (RegName × RegName) := [("r139_col", "r85_col"), ("r139_group", "r85_group"), ("r139_lane", "r85_lane"), ("r139_left", "r85_left"), ("r139_right", "r85_right"), ("r139_row", "r85_row"), ("r139_value", "r85_value"), ("r85_col", "r139_col"), ("r85_group", "r139_group"), ("r85_lane", "r139_lane"), ("r85_left", "r139_left"), ("r85_right", "r139_right"), ("r85_row", "r139_row"), ("r85_value", "r139_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_13", "candidate_vbmm_4"), ("candidate_vbmm_4", "candidate_vbmm_13"), ("candidate_vto_copy_27", "candidate_vto_copy_42"), ("candidate_vto_copy_28", "candidate_vto_copy_43"), ("candidate_vto_copy_42", "candidate_vto_copy_27"), ("candidate_vto_copy_43", "candidate_vto_copy_28")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_27", "candidate_vto_copy_28", "candidate_vbmm_4"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 439 4) (slice body 727 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 439 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 727 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At439.At439.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At727

namespace At1015
private def regs : List (RegName × RegName) := [("r193_col", "r85_col"), ("r193_group", "r85_group"), ("r193_lane", "r85_lane"), ("r193_left", "r85_left"), ("r193_right", "r85_right"), ("r193_row", "r85_row"), ("r193_value", "r85_value"), ("r85_col", "r193_col"), ("r85_group", "r193_group"), ("r85_lane", "r193_lane"), ("r85_left", "r193_left"), ("r85_right", "r193_right"), ("r85_row", "r193_row"), ("r85_value", "r193_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_22", "candidate_vbmm_4"), ("candidate_vbmm_4", "candidate_vbmm_22"), ("candidate_vto_copy_27", "candidate_vto_copy_57"), ("candidate_vto_copy_28", "candidate_vto_copy_58"), ("candidate_vto_copy_57", "candidate_vto_copy_27"), ("candidate_vto_copy_58", "candidate_vto_copy_28")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_27", "candidate_vto_copy_28", "candidate_vbmm_4"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 439 4) (slice body 1015 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 439 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1015 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At439.At439.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1015
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of439

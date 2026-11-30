import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At453
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of453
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

namespace At741
private def regs : List (RegName × RegName) := [("r142_col", "r88_col"), ("r142_lane", "r88_lane"), ("r142_left", "r88_left"), ("r142_right", "r88_right"), ("r142_row", "r88_row"), ("r142_value", "r88_value"), ("r88_col", "r142_col"), ("r88_lane", "r142_lane"), ("r88_left", "r142_left"), ("r88_right", "r142_right"), ("r88_row", "r142_row"), ("r88_value", "r142_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vmm_11", "candidate_vmm_5"), ("candidate_vmm_5", "candidate_vmm_11"), ("candidate_vto_copy_29", "candidate_vto_copy_44"), ("candidate_vto_copy_30", "candidate_vto_copy_45"), ("candidate_vto_copy_44", "candidate_vto_copy_29"), ("candidate_vto_copy_45", "candidate_vto_copy_30")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vmm_5"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 453 8) (slice body 741 8) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 453 8) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 741 8) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At453.At453.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At741

namespace At1029
private def regs : List (RegName × RegName) := [("r196_col", "r88_col"), ("r196_lane", "r88_lane"), ("r196_left", "r88_left"), ("r196_right", "r88_right"), ("r196_row", "r88_row"), ("r196_value", "r88_value"), ("r88_col", "r196_col"), ("r88_lane", "r196_lane"), ("r88_left", "r196_left"), ("r88_right", "r196_right"), ("r88_row", "r196_row"), ("r88_value", "r196_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vmm_17", "candidate_vmm_5"), ("candidate_vmm_5", "candidate_vmm_17"), ("candidate_vto_copy_29", "candidate_vto_copy_59"), ("candidate_vto_copy_30", "candidate_vto_copy_60"), ("candidate_vto_copy_59", "candidate_vto_copy_29"), ("candidate_vto_copy_60", "candidate_vto_copy_30")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vmm_5"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 453 8) (slice body 1029 8) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 453 8) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1029 8) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At453.At453.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1029
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of453

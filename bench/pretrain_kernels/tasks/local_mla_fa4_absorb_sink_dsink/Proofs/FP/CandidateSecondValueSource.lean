import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateSecondValueSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev newBody := SourceLayout.candidate
private abbrev oldBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev newBounds := BufferBounds.bounds

private def registerSwaps : List (RegName × RegName) :=
  [("r79_z", "r81_z"),
   ("r79_value", "r81_value"),
   ("r80_row", "r82_row"),
   ("r80_col", "r82_col"),
   ("r80_lane", "r82_lane"),
   ("r80_group", "r82_group"),
   ("r80_left", "r82_left"),
   ("r80_right", "r82_right"),
   ("r80_value", "r82_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vsoftmax_1", "candidate_vsoftmax_3"),
   ("candidate_vto_copy_29", "candidate_vto_copy_42"),
   ("candidate_vbmm_5", "candidate_vbmm_9"),
   ("candidate_vbmm_1", "candidate_vbmm_5")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_1",
   "candidate_vbmm_5",
   "candidate_vsoftmax_1",
   "candidate_vto_copy_29"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 407).take 9) ((newBody.drop 426).take 9) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 407).take 9) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M oldBounds ((oldBody.drop 407).take 9) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 426).take 9) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (capacity0 M) _ ran.safe
  obtain ⟨actual, safe⟩ := source0.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateSecondValueSource

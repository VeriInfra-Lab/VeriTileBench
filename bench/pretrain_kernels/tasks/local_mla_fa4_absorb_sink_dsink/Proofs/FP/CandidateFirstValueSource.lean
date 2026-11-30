import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateFirstValueSource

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
  [("r66_z", "r67_z"),
   ("r67_value", "r68_value"),
   ("r66_value", "r67_value"),
   ("r67_row", "r68_row"),
   ("r67_col", "r68_col"),
   ("r67_lane", "r68_lane"),
   ("r67_group", "r68_group"),
   ("r67_left", "r68_left"),
   ("r67_right", "r68_right")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vsoftmax", "candidate_vsoftmax_2"),
   ("candidate_vto_copy_25", "candidate_vto_copy_38"),
   ("candidate_vbmm_1", "candidate_vbmm_5"),
   ("candidate_vbmm_3", "candidate_vbmm_7")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_1",
   "candidate_vbmm_3",
   "candidate_vsoftmax",
   "candidate_vto_copy_25"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 341).take 9) ((newBody.drop 349).take 9) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 341).take 9) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M oldBounds ((oldBody.drop 341).take 9) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 349).take 9) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (capacity0 M) _ ran.safe
  obtain ⟨actual, safe⟩ := source0.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateFirstValueSource

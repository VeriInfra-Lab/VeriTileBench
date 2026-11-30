import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateSecondScoreSource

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
  [("r75_z", "r77_z"),
   ("r73_z", "r75_z"),
   ("r71_z", "r73_z"),
   ("r75_value", "r77_value"),
   ("r73_value", "r75_value"),
   ("r71_value", "r73_value"),
   ("r74_z", "r76_z"),
   ("r72_z", "r74_z"),
   ("r74_value", "r76_value"),
   ("r72_value", "r74_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vbmm_4", "candidate_vbmm_8"),
   ("candidate_vmul_21", "candidate_vmul_23"),
   ("candidate_vadd_7", "candidate_vadd_11"),
   ("candidate_vsub_3", "candidate_vsub_5"),
   ("candidate_vgt_1", "candidate_vgt_3"),
   ("candidate_vmasked_fill_3", "candidate_vmasked_fill_5")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_7",
   "candidate_vbmm_4",
   "candidate_vgt_1",
   "candidate_vmasked_fill_3",
   "candidate_vmul_21",
   "candidate_vsub_3"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 364).take 13) ((newBody.drop 383).take 13) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 364).take 13) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

private theorem source1 : ProgramCorrespondence names ((oldBody.drop 377).take 9) ((newBody.drop 396).take 9) := by
  prove_reduction_correspondence

private theorem capacity1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 377).take 9) := by
  prove_bound_transfer capacity

#axiomsClean source1
#axiomsClean capacity1

private theorem old_partition : ((oldBody.drop 364).take 13) ++
      (((oldBody.drop 377).take 9)) = ((oldBody.drop 364).take 22) := rfl

private theorem new_partition : ((newBody.drop 383).take 13) ++
      (((newBody.drop 396).take 9)) = ((newBody.drop 383).take 22) := rfl

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (next : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact next
  | cons step _ ih => exact .cons step ih

private theorem correspondence : ProgramCorrespondence names ((oldBody.drop 364).take 22) ((newBody.drop 383).take 22) := by
  rw [← old_partition, ← new_partition]
  exact join (source0)
    (source1)

private theorem transfer_bounds (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 364).take 22) := by
  rw [← old_partition]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity0 M)
    (capacity1 M)

#axiomsClean old_partition
#axiomsClean new_partition
#axiomsClean join
#axiomsClean correspondence
#axiomsClean transfer_bounds

theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M oldBounds ((oldBody.drop 364).take 22) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 383).take 22) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (transfer_bounds M) _ ran.safe
  obtain ⟨actual, safe⟩ := correspondence.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateSecondScoreSource

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateFirstScoreSource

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
  [("r57_row", "r58_row"),
   ("r57_col", "r58_col"),
   ("r57_lane", "r58_lane"),
   ("r57_group", "r58_group"),
   ("r57_left", "r58_left"),
   ("r57_right", "r58_right"),
   ("r62_value", "r63_value"),
   ("r61_value", "r62_value"),
   ("r60_value", "r61_value"),
   ("r59_value", "r60_value"),
   ("r58_value", "r59_value"),
   ("r57_value", "r58_value"),
   ("r62_z", "r63_z"),
   ("r61_z", "r62_z"),
   ("r60_z", "r61_z"),
   ("r59_z", "r60_z"),
   ("r58_z", "r59_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vto_copy_22", "candidate_vto_copy_35"),
   ("candidate_vto_copy_23", "candidate_vto_copy_36"),
   ("candidate_vbmm_2", "candidate_vbmm_6"),
   ("candidate_vmul_20", "candidate_vmul_22"),
   ("candidate_vadd_6", "candidate_vadd_10"),
   ("candidate_vsub_2", "candidate_vsub_4"),
   ("candidate_vgt", "candidate_vgt_2"),
   ("candidate_vmasked_fill_2", "candidate_vmasked_fill_4")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_6",
   "candidate_vbmm_2",
   "candidate_vgt",
   "candidate_vmasked_fill_2",
   "candidate_vmul_20",
   "candidate_vsub_2",
   "candidate_vto_copy_22",
   "candidate_vto_copy_23"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 294).take 13) ((newBody.drop 302).take 13) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 294).take 13) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

private theorem source1 : ProgramCorrespondence names ((oldBody.drop 307).take 13) ((newBody.drop 315).take 13) := by
  prove_reduction_correspondence

private theorem capacity1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 307).take 13) := by
  prove_bound_transfer capacity

#axiomsClean source1
#axiomsClean capacity1

private theorem old_partition : ((oldBody.drop 294).take 13) ++
      (((oldBody.drop 307).take 13)) = ((oldBody.drop 294).take 26) := rfl

private theorem new_partition : ((newBody.drop 302).take 13) ++
      (((newBody.drop 315).take 13)) = ((newBody.drop 302).take 26) := rfl

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (next : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact next
  | cons step _ ih => exact .cons step ih

private theorem correspondence : ProgramCorrespondence names ((oldBody.drop 294).take 26) ((newBody.drop 302).take 26) := by
  rw [← old_partition, ← new_partition]
  exact join (source0)
    (source1)

private theorem transfer_bounds (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 294).take 26) := by
  rw [← old_partition]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity0 M)
    (capacity1 M)

#axiomsClean old_partition
#axiomsClean new_partition
#axiomsClean join
#axiomsClean correspondence
#axiomsClean transfer_bounds

theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M oldBounds ((oldBody.drop 294).take 26) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 302).take 26) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (transfer_bounds M) _ ran.safe
  obtain ⟨actual, safe⟩ := correspondence.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateFirstScoreSource

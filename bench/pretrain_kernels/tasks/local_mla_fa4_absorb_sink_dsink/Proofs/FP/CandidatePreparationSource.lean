import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidatePreparationSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev newBody := SourceLayout.candidate
private abbrev oldBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev newBounds := BufferBounds.bounds

private def registerSwaps : List (RegName × RegName) :=
  [("r16_row", "r18_row"),
   ("r16_col", "r18_col"),
   ("r16_lane", "r18_lane"),
   ("r16_left", "r18_left"),
   ("r16_right", "r18_right"),
   ("r48_value", "r50_value"),
   ("r46_value", "r48_value"),
   ("r44_value", "r46_value"),
   ("r42_value", "r44_value"),
   ("r40_value", "r42_value"),
   ("r38_value", "r40_value"),
   ("r36_value", "r38_value"),
   ("r34_value", "r36_value"),
   ("r32_value", "r34_value"),
   ("r30_value", "r32_value"),
   ("r28_value", "r30_value"),
   ("r26_value", "r28_value"),
   ("r24_value", "r26_value"),
   ("r22_value", "r24_value"),
   ("r20_value", "r22_value"),
   ("r18_value", "r20_value"),
   ("r16_value", "r18_value"),
   ("r23_z", "r25_z"),
   ("r21_z", "r23_z"),
   ("r19_z", "r21_z"),
   ("r17_z", "r19_z"),
   ("r47_value", "r49_value"),
   ("r45_value", "r47_value"),
   ("r43_value", "r45_value"),
   ("r41_value", "r43_value"),
   ("r39_value", "r41_value"),
   ("r37_value", "r39_value"),
   ("r35_value", "r37_value"),
   ("r33_value", "r35_value"),
   ("r31_value", "r33_value"),
   ("r29_value", "r31_value"),
   ("r27_value", "r29_value"),
   ("r25_value", "r27_value"),
   ("r23_value", "r25_value"),
   ("r21_value", "r23_value"),
   ("r19_value", "r21_value"),
   ("r17_value", "r19_value"),
   ("r24_z", "r26_z"),
   ("r22_z", "r24_z"),
   ("r20_z", "r22_z"),
   ("r18_z", "r20_z"),
   ("r19_lane", "r21_lane"),
   ("r25_row", "r27_row"),
   ("r25_col", "r27_col"),
   ("r25_lane", "r27_lane"),
   ("r25_left", "r27_left"),
   ("r25_right", "r27_right"),
   ("r26_row", "r28_row"),
   ("r26_col", "r28_col"),
   ("r26_lane", "r28_lane"),
   ("r26_left", "r28_left"),
   ("r26_right", "r28_right"),
   ("r47_z", "r49_z"),
   ("r45_z", "r47_z"),
   ("r43_z", "r45_z"),
   ("r41_z", "r43_z"),
   ("r39_z", "r41_z"),
   ("r37_z", "r39_z"),
   ("r35_z", "r37_z"),
   ("r33_z", "r35_z"),
   ("r31_z", "r33_z"),
   ("r29_z", "r31_z"),
   ("r27_z", "r29_z"),
   ("r48_z", "r50_z"),
   ("r46_z", "r48_z"),
   ("r44_z", "r46_z"),
   ("r42_z", "r44_z"),
   ("r40_z", "r42_z"),
   ("r38_z", "r40_z"),
   ("r36_z", "r38_z"),
   ("r34_z", "r36_z"),
   ("r32_z", "r34_z"),
   ("r30_z", "r32_z"),
   ("r28_z", "r30_z"),
   ("r29_lane", "r31_lane")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vto_copy_19", "candidate_vto_copy_22"),
   ("candidate_vto_copy_16", "candidate_vto_copy_19"),
   ("candidate_vmul_18", "candidate_vmul_19"),
   ("candidate_vmul_17", "candidate_vmul_18"),
   ("candidate_vmul_16", "candidate_vmul_17"),
   ("candidate_vmul_15", "candidate_vmul_16"),
   ("candidate_vmul_14", "candidate_vmul_15"),
   ("candidate_vmul_13", "candidate_vmul_14"),
   ("candidate_vmul_12", "candidate_vmul_13"),
   ("candidate_vmul_11", "candidate_vmul_12"),
   ("candidate_vmul_10", "candidate_vmul_11"),
   ("candidate_vmul_9", "candidate_vmul_10"),
   ("candidate_vmul_8", "candidate_vmul_9"),
   ("candidate_vmul_7", "candidate_vmul_8"),
   ("candidate_vto_copy_17", "candidate_vto_copy_20"),
   ("candidate_vto_copy_18", "candidate_vto_copy_21")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_2",
   "candidate_vadd_3",
   "candidate_vadd_4",
   "candidate_vadd_5",
   "candidate_vcat",
   "candidate_vcat_1",
   "candidate_vmean",
   "candidate_vmean_1",
   "candidate_vmm",
   "candidate_vmm_1",
   "candidate_vmm_2",
   "candidate_vmul_10",
   "candidate_vmul_11",
   "candidate_vmul_12",
   "candidate_vmul_13",
   "candidate_vmul_14",
   "candidate_vmul_15",
   "candidate_vmul_16",
   "candidate_vmul_17",
   "candidate_vmul_18",
   "candidate_vmul_7",
   "candidate_vmul_8",
   "candidate_vmul_9",
   "candidate_vpow_1",
   "candidate_vpow_2",
   "candidate_vrsqrt",
   "candidate_vrsqrt_1",
   "candidate_vsub",
   "candidate_vsub_1",
   "candidate_vto_copy",
   "candidate_vto_copy_1",
   "candidate_vto_copy_16",
   "candidate_vto_copy_17",
   "candidate_vto_copy_18",
   "candidate_vto_copy_19",
   "candidate_vto_copy_2",
   "candidate_vto_copy_3",
   "candidate_vto_copy_4",
   "input0"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 80).take 24) ((newBody.drop 90).take 24) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 80).take 24) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

private theorem source1 : ProgramCorrespondence names ((oldBody.drop 104).take 20) ((newBody.drop 114).take 20) := by
  prove_reduction_correspondence

private theorem capacity1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 104).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source1
#axiomsClean capacity1

private theorem source2 : ProgramCorrespondence names ((oldBody.drop 124).take 26) ((newBody.drop 134).take 26) := by
  prove_reduction_correspondence

private theorem capacity2 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 124).take 26) := by
  prove_bound_transfer capacity

#axiomsClean source2
#axiomsClean capacity2

private theorem source3 : ProgramCorrespondence names ((oldBody.drop 150).take 21) ((newBody.drop 160).take 21) := by
  prove_reduction_correspondence

private theorem capacity3 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 150).take 21) := by
  prove_bound_transfer capacity

#axiomsClean source3
#axiomsClean capacity3

private theorem source4 : ProgramCorrespondence names ((oldBody.drop 171).take 20) ((newBody.drop 181).take 20) := by
  prove_reduction_correspondence

private theorem capacity4 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 171).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source4
#axiomsClean capacity4

private theorem source5 : ProgramCorrespondence names ((oldBody.drop 191).take 20) ((newBody.drop 201).take 20) := by
  prove_reduction_correspondence

private theorem capacity5 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 191).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source5
#axiomsClean capacity5

private theorem source6 : ProgramCorrespondence names ((oldBody.drop 211).take 20) ((newBody.drop 221).take 20) := by
  prove_reduction_correspondence

private theorem capacity6 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 211).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source6
#axiomsClean capacity6

private theorem source7 : ProgramCorrespondence names ((oldBody.drop 231).take 20) ((newBody.drop 241).take 20) := by
  prove_reduction_correspondence

private theorem capacity7 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 231).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source7
#axiomsClean capacity7

private theorem source8 : ProgramCorrespondence names ((oldBody.drop 251).take 5) ((newBody.drop 261).take 5) := by
  prove_reduction_correspondence

private theorem capacity8 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 251).take 5) := by
  prove_bound_transfer capacity

#axiomsClean source8
#axiomsClean capacity8

private theorem old_partition : ((oldBody.drop 80).take 24) ++
      (((oldBody.drop 104).take 20) ++
      (((oldBody.drop 124).take 26) ++
      (((oldBody.drop 150).take 21) ++
      (((oldBody.drop 171).take 20) ++
      (((oldBody.drop 191).take 20) ++
      (((oldBody.drop 211).take 20) ++
      (((oldBody.drop 231).take 20) ++
      (((oldBody.drop 251).take 5))))))))) = ((oldBody.drop 80).take 176) := rfl

private theorem new_partition : ((newBody.drop 90).take 24) ++
      (((newBody.drop 114).take 20) ++
      (((newBody.drop 134).take 26) ++
      (((newBody.drop 160).take 21) ++
      (((newBody.drop 181).take 20) ++
      (((newBody.drop 201).take 20) ++
      (((newBody.drop 221).take 20) ++
      (((newBody.drop 241).take 20) ++
      (((newBody.drop 261).take 5))))))))) = ((newBody.drop 90).take 176) := rfl

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (next : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact next
  | cons step _ ih => exact .cons step ih

private theorem correspondence : ProgramCorrespondence names ((oldBody.drop 80).take 176) ((newBody.drop 90).take 176) := by
  rw [← old_partition, ← new_partition]
  exact join (source0)
    (join (source1)
    (join (source2)
    (join (source3)
    (join (source4)
    (join (source5)
    (join (source6)
    (join (source7)
    (source8))))))))

private theorem transfer_bounds (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 80).take 176) := by
  rw [← old_partition]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity0 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity1 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity2 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity3 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity4 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity5 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity6 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity7 M)
    (capacity8 M))))))))

#axiomsClean old_partition
#axiomsClean new_partition
#axiomsClean join
#axiomsClean correspondence
#axiomsClean transfer_bounds

theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M oldBounds ((oldBody.drop 80).take 176) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 90).take 176) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (transfer_bounds M) _ ran.safe
  obtain ⟨actual, safe⟩ := correspondence.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidatePreparationSource

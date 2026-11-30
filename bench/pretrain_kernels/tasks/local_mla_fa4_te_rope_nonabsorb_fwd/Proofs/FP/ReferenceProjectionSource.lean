import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.original.surfaceBody
private abbrev newBody := SourceLayout.reference
private abbrev oldBounds := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
private abbrev newBounds := BufferBounds.bounds

private def registerSwaps : List (RegName × RegName) :=
  [("r30_z", "r44_z"),
   ("r16_z", "r30_z"),
   ("r30_value", "r44_value"),
   ("r16_value", "r30_value"),
   ("r31_z", "r45_z"),
   ("r17_z", "r31_z"),
   ("r31_value", "r45_value"),
   ("r17_value", "r31_value"),
   ("r18_row", "r32_row"),
   ("r18_col", "r32_col"),
   ("r18_lane", "r32_lane"),
   ("r18_left", "r32_left"),
   ("r18_right", "r32_right"),
   ("r32_value", "r46_value"),
   ("r18_value", "r32_value"),
   ("r33_z", "r47_z"),
   ("r19_z", "r33_z"),
   ("r33_value", "r47_value"),
   ("r19_value", "r33_value"),
   ("r34_z", "r48_z"),
   ("r20_z", "r34_z"),
   ("r34_value", "r48_value"),
   ("r20_value", "r34_value"),
   ("r35_z", "r49_z"),
   ("r21_z", "r35_z"),
   ("r21_lane", "r35_lane"),
   ("r35_value", "r49_value"),
   ("r21_value", "r35_value"),
   ("r36_z", "r50_z"),
   ("r22_z", "r36_z"),
   ("r36_value", "r50_value"),
   ("r22_value", "r36_value"),
   ("r23_z", "r37_z"),
   ("r37_value", "r51_value"),
   ("r23_value", "r37_value"),
   ("r24_z", "r38_z"),
   ("r24_value", "r38_value"),
   ("r25_z", "r39_z"),
   ("r25_value", "r39_value"),
   ("r26_z", "r40_z"),
   ("r26_value", "r40_value"),
   ("r27_row", "r41_row"),
   ("r27_col", "r41_col"),
   ("r27_lane", "r41_lane"),
   ("r27_left", "r41_left"),
   ("r27_right", "r41_right"),
   ("r27_value", "r41_value"),
   ("r28_row", "r42_row"),
   ("r28_col", "r42_col"),
   ("r28_lane", "r42_lane"),
   ("r28_left", "r42_left"),
   ("r28_right", "r42_right"),
   ("r28_value", "r42_value"),
   ("r29_z", "r43_z"),
   ("r29_value", "r43_value"),
   ("r31_lane", "r45_lane"),
   ("r32_z", "r46_z"),
   ("r37_row", "r51_row"),
   ("r37_col", "r51_col"),
   ("r37_lane", "r51_lane"),
   ("r37_left", "r51_left"),
   ("r37_right", "r51_right")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vto_copy_16", "vto_copy_20"),
   ("vpow_1", "vpow_3"),
   ("vmul_7", "vmul_13"),
   ("vmul_8", "vmul_14"),
   ("vto_copy_17", "vto_copy_21"),
   ("vto_copy_18", "vto_copy_22"),
   ("vpow_2", "vpow_4"),
   ("vmul_9", "vmul_15"),
   ("vmul_10", "vmul_16"),
   ("vto_copy_19", "vto_copy_23")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["input0",
   "vadd_2",
   "vadd_3",
   "vmasked_fill",
   "vmean",
   "vmean_1",
   "vmm",
   "vmm_1",
   "vmm_2",
   "vmm_3",
   "vmul_10",
   "vmul_7",
   "vmul_8",
   "vmul_9",
   "vpow_1",
   "vpow_2",
   "vrsqrt",
   "vrsqrt_1",
   "vto_copy",
   "vto_copy_1",
   "vto_copy_16",
   "vto_copy_17",
   "vto_copy_18",
   "vto_copy_19",
   "vto_copy_2",
   "vto_copy_3",
   "vto_copy_4",
   "vto_copy_5",
   "vtriu"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 80).take 22) ((newBody.drop 149).take 22) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 80).take 22) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

private theorem source1 : ProgramCorrespondence names ((oldBody.drop 102).take 21) ((newBody.drop 171).take 21) := by
  prove_reduction_correspondence

private theorem capacity1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 102).take 21) := by
  prove_bound_transfer capacity

#axiomsClean source1
#axiomsClean capacity1

private theorem source2 : ProgramCorrespondence names ((oldBody.drop 123).take 23) ((newBody.drop 192).take 23) := by
  prove_reduction_correspondence

private theorem capacity2 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 123).take 23) := by
  prove_bound_transfer capacity

#axiomsClean source2
#axiomsClean capacity2

private theorem source3 : ProgramCorrespondence names ((oldBody.drop 146).take 24) ((newBody.drop 215).take 24) := by
  prove_reduction_correspondence

private theorem capacity3 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 146).take 24) := by
  prove_bound_transfer capacity

#axiomsClean source3
#axiomsClean capacity3

private theorem source4 : ProgramCorrespondence names ((oldBody.drop 170).take 20) ((newBody.drop 239).take 20) := by
  prove_reduction_correspondence

private theorem capacity4 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 170).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source4
#axiomsClean capacity4

private theorem source5 : ProgramCorrespondence names ((oldBody.drop 190).take 13) ((newBody.drop 259).take 13) := by
  prove_reduction_correspondence

private theorem capacity5 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 190).take 13) := by
  prove_bound_transfer capacity

#axiomsClean source5
#axiomsClean capacity5

private theorem old_partition : ((oldBody.drop 80).take 22) ++
      (((oldBody.drop 102).take 21) ++
      (((oldBody.drop 123).take 23) ++
      (((oldBody.drop 146).take 24) ++
      (((oldBody.drop 170).take 20) ++
      (((oldBody.drop 190).take 13)))))) = ((oldBody.drop 80).take 123) := rfl

private theorem new_partition : ((newBody.drop 149).take 22) ++
      (((newBody.drop 171).take 21) ++
      (((newBody.drop 192).take 23) ++
      (((newBody.drop 215).take 24) ++
      (((newBody.drop 239).take 20) ++
      (((newBody.drop 259).take 13)))))) = ((newBody.drop 149).take 123) := rfl

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (next : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact next
  | cons step _ ih => exact .cons step ih

private theorem correspondence : ProgramCorrespondence names ((oldBody.drop 80).take 123) ((newBody.drop 149).take 123) := by
  rw [← old_partition, ← new_partition]
  exact join (source0)
    (join (source1)
    (join (source2)
    (join (source3)
    (join (source4)
    (source5)))))

private theorem transfer_bounds (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 80).take 123) := by
  rw [← old_partition]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity0 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity1 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity2 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity3 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity4 M)
    (capacity5 M)))))

#axiomsClean old_partition
#axiomsClean new_partition
#axiomsClean join
#axiomsClean correspondence
#axiomsClean transfer_bounds

theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M oldBounds ((oldBody.drop 80).take 123) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 149).take 123) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (transfer_bounds M) _ ran.safe
  obtain ⟨actual, safe⟩ := correspondence.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceProjectionSource

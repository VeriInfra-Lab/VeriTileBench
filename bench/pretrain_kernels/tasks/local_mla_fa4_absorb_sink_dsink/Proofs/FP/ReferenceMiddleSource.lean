import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceMiddleSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev newBody := SourceLayout.original
private abbrev oldBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev newBounds := BufferBounds.bounds

private def registerSwaps : List (RegName × RegName) :=
  [("r18_row", "r20_row"),
   ("r18_col", "r20_col"),
   ("r18_lane", "r20_lane"),
   ("r18_left", "r20_left"),
   ("r18_right", "r20_right"),
   ("r50_value", "r52_value"),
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
   ("r25_z", "r27_z"),
   ("r23_z", "r25_z"),
   ("r21_z", "r23_z"),
   ("r19_z", "r21_z"),
   ("r51_value", "r53_value"),
   ("r49_value", "r51_value"),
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
   ("r26_z", "r28_z"),
   ("r24_z", "r26_z"),
   ("r22_z", "r24_z"),
   ("r20_z", "r22_z"),
   ("r21_lane", "r23_lane"),
   ("r27_row", "r29_row"),
   ("r27_col", "r29_col"),
   ("r27_lane", "r29_lane"),
   ("r27_left", "r29_left"),
   ("r27_right", "r29_right"),
   ("r28_row", "r30_row"),
   ("r28_col", "r30_col"),
   ("r28_lane", "r30_lane"),
   ("r28_left", "r30_left"),
   ("r28_right", "r30_right"),
   ("r35_z", "r37_z"),
   ("r33_z", "r35_z"),
   ("r31_z", "r33_z"),
   ("r29_z", "r31_z"),
   ("r50_z", "r52_z"),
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
   ("r31_lane", "r33_lane"),
   ("r37_row", "r39_row"),
   ("r37_col", "r39_col"),
   ("r37_lane", "r39_lane"),
   ("r37_left", "r39_left"),
   ("r37_right", "r39_right"),
   ("r51_z", "r53_z"),
   ("r49_z", "r51_z"),
   ("r47_z", "r49_z"),
   ("r45_z", "r47_z"),
   ("r43_z", "r45_z"),
   ("r41_z", "r43_z"),
   ("r39_z", "r41_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vto_copy_19", "vto_copy_22"),
   ("vto_copy_16", "vto_copy_19"),
   ("vmul_18", "vmul_19"),
   ("vmul_17", "vmul_18"),
   ("vmul_16", "vmul_17"),
   ("vmul_15", "vmul_16"),
   ("vmul_14", "vmul_15"),
   ("vmul_13", "vmul_14"),
   ("vmul_12", "vmul_13"),
   ("vmul_11", "vmul_12"),
   ("vmul_10", "vmul_11"),
   ("vmul_9", "vmul_10"),
   ("vmul_8", "vmul_9"),
   ("vmul_7", "vmul_8"),
   ("vto_copy_17", "vto_copy_20"),
   ("vto_copy_18", "vto_copy_21")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["input0",
   "vadd_2",
   "vadd_3",
   "vadd_4",
   "vadd_5",
   "vcat",
   "vcat_1",
   "vmean",
   "vmean_1",
   "vmm",
   "vmm_1",
   "vmm_2",
   "vmm_3",
   "vmul_10",
   "vmul_11",
   "vmul_12",
   "vmul_13",
   "vmul_14",
   "vmul_15",
   "vmul_16",
   "vmul_17",
   "vmul_18",
   "vmul_7",
   "vmul_8",
   "vmul_9",
   "vpow_1",
   "vpow_2",
   "vrsqrt",
   "vrsqrt_1",
   "vsub",
   "vsub_1",
   "vto_copy",
   "vto_copy_1",
   "vto_copy_16",
   "vto_copy_17",
   "vto_copy_18",
   "vto_copy_19",
   "vto_copy_2",
   "vto_copy_3",
   "vto_copy_4",
   "vto_copy_5"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 89).take 24) ((newBody.drop 99).take 24) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 89).take 24) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

private theorem source1 : ProgramCorrespondence names ((oldBody.drop 113).take 20) ((newBody.drop 123).take 20) := by
  prove_reduction_correspondence

private theorem capacity1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 113).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source1
#axiomsClean capacity1

private theorem source2 : ProgramCorrespondence names ((oldBody.drop 133).take 26) ((newBody.drop 143).take 26) := by
  prove_reduction_correspondence

private theorem capacity2 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 133).take 26) := by
  prove_bound_transfer capacity

#axiomsClean source2
#axiomsClean capacity2

private theorem source3 : ProgramCorrespondence names ((oldBody.drop 159).take 21) ((newBody.drop 169).take 21) := by
  prove_reduction_correspondence

private theorem capacity3 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 159).take 21) := by
  prove_bound_transfer capacity

#axiomsClean source3
#axiomsClean capacity3

private theorem source4 : ProgramCorrespondence names ((oldBody.drop 180).take 23) ((newBody.drop 190).take 23) := by
  prove_reduction_correspondence

private theorem capacity4 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 180).take 23) := by
  prove_bound_transfer capacity

#axiomsClean source4
#axiomsClean capacity4

private theorem source5 : ProgramCorrespondence names ((oldBody.drop 203).take 20) ((newBody.drop 213).take 20) := by
  prove_reduction_correspondence

private theorem capacity5 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 203).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source5
#axiomsClean capacity5

private theorem source6 : ProgramCorrespondence names ((oldBody.drop 223).take 20) ((newBody.drop 233).take 20) := by
  prove_reduction_correspondence

private theorem capacity6 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 223).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source6
#axiomsClean capacity6

private theorem source7 : ProgramCorrespondence names ((oldBody.drop 243).take 20) ((newBody.drop 253).take 20) := by
  prove_reduction_correspondence

private theorem capacity7 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 243).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source7
#axiomsClean capacity7

private theorem source8 : ProgramCorrespondence names ((oldBody.drop 263).take 10) ((newBody.drop 273).take 10) := by
  prove_reduction_correspondence

private theorem capacity8 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 263).take 10) := by
  prove_bound_transfer capacity

#axiomsClean source8
#axiomsClean capacity8

private theorem old_partition : ((oldBody.drop 89).take 24) ++
      (((oldBody.drop 113).take 20) ++
      (((oldBody.drop 133).take 26) ++
      (((oldBody.drop 159).take 21) ++
      (((oldBody.drop 180).take 23) ++
      (((oldBody.drop 203).take 20) ++
      (((oldBody.drop 223).take 20) ++
      (((oldBody.drop 243).take 20) ++
      (((oldBody.drop 263).take 10))))))))) = ((oldBody.drop 89).take 184) := rfl

private theorem new_partition : ((newBody.drop 99).take 24) ++
      (((newBody.drop 123).take 20) ++
      (((newBody.drop 143).take 26) ++
      (((newBody.drop 169).take 21) ++
      (((newBody.drop 190).take 23) ++
      (((newBody.drop 213).take 20) ++
      (((newBody.drop 233).take 20) ++
      (((newBody.drop 253).take 20) ++
      (((newBody.drop 273).take 10))))))))) = ((newBody.drop 99).take 184) := rfl

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (next : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact next
  | cons step _ ih => exact .cons step ih

private theorem correspondence : ProgramCorrespondence names ((oldBody.drop 89).take 184) ((newBody.drop 99).take 184) := by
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
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 89).take 184) := by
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
    (ran : Trace M oldBounds ((oldBody.drop 89).take 184) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 99).take 184) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (transfer_bounds M) _ ran.safe
  obtain ⟨actual, safe⟩ := correspondence.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceMiddleSource

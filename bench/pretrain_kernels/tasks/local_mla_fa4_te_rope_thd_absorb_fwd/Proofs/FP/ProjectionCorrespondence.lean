import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ProjectionCorrespondence

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
attribute [local irreducible] Transfers

private def regNames : List (RegName × RegName) :=
  [("r16_col", "r41_col"), ("r16_lane", "r41_lane"), ("r16_left", "r41_left"),
   ("r16_right", "r41_right"), ("r16_row", "r41_row"), ("r16_value", "r41_value"),
   ("r17_value", "r42_value"), ("r17_z", "r42_z"), ("r18_value", "r43_value"),
   ("r18_z", "r43_z"), ("r19_lane", "r44_lane"), ("r19_value", "r44_value"),
   ("r19_z", "r44_z"), ("r20_value", "r45_value"), ("r20_z", "r45_z"),
   ("r21_value", "r46_value"), ("r21_z", "r46_z"), ("r22_value", "r47_value"),
   ("r22_z", "r47_z"), ("r23_value", "r48_value"), ("r23_z", "r48_z"),
   ("r24_value", "r49_value"), ("r24_z", "r49_z"), ("r25_col", "r50_col"),
   ("r25_lane", "r50_lane"), ("r25_left", "r50_left"), ("r25_right", "r50_right"),
   ("r25_row", "r50_row"), ("r25_value", "r50_value"), ("r26_col", "r51_col"),
   ("r26_lane", "r51_lane"), ("r26_left", "r51_left"), ("r26_right", "r51_right"),
   ("r26_row", "r51_row"), ("r26_value", "r51_value"), ("r27_value", "r52_value"),
   ("r27_z", "r52_z"), ("r28_value", "r53_value"), ("r28_z", "r53_z"),
   ("r29_lane", "r54_lane"), ("r29_value", "r54_value"), ("r29_z", "r54_z"),
   ("r30_value", "r55_value"), ("r30_z", "r55_z"), ("r31_value", "r56_value"),
   ("r31_z", "r56_z"), ("r32_value", "r57_value"), ("r32_z", "r57_z"),
   ("r33_value", "r58_value"), ("r33_z", "r58_z"), ("r34_value", "r59_value"),
   ("r34_z", "r59_z")]

private def regionNames : List (RegionName × RegionName) :=
  [("candidate_vadd_3", "vadd_3"), ("candidate_vadd_4", "vadd_4"),
   ("candidate_vmean", "vmean"), ("candidate_vmean_1", "vmean_1"),
   ("candidate_vmm", "vmm"), ("candidate_vmm_1", "vmm_1"),
   ("candidate_vmm_2", "vmm_2"), ("candidate_vmul_13", "vmul_13"),
   ("candidate_vmul_14", "vmul_14"), ("candidate_vmul_15", "vmul_15"),
   ("candidate_vmul_16", "vmul_16"), ("candidate_vpow_3", "vpow_3"),
   ("candidate_vpow_4", "vpow_4"), ("candidate_vrsqrt", "vrsqrt"),
   ("candidate_vrsqrt_1", "vrsqrt_1"), ("candidate_vto_copy", "vto_copy"),
   ("candidate_vto_copy_1", "vto_copy_1"), ("candidate_vto_copy_2", "vto_copy_2"),
   ("candidate_vto_copy_20", "vto_copy_20"), ("candidate_vto_copy_21", "vto_copy_21"),
   ("candidate_vto_copy_22", "vto_copy_22"), ("candidate_vto_copy_23", "vto_copy_23"),
   ("candidate_vto_copy_3", "vto_copy_3"), ("candidate_vto_copy_4", "vto_copy_4"),
   ("candidate_vto_copy_5", "vto_copy_5"), ("candidate_vto_copy_6", "vto_copy_6")]

def names : Renaming :=
  ⟨regNames.foldl (fun p q => p.trans (Equiv.swap q.1 q.2)) (Equiv.refl _),
    regionNames.foldl (fun p q => p.trans (Equiv.swap q.1 q.2)) (Equiv.refl _)⟩

abbrev candidate (shifted : Bool) := (SourceLayout.candidateBody shifted).drop 80 |>.take 106
abbrev reference (shifted : Bool) := (SourceLayout.referenceBody shifted).drop 195 |>.take 106

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (second : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact second
  | cons step tail ih => exact .cons step ih

private abbrev limits := BufferBounds.bounds
private abbrev mappedLimits := RegisterRenaming.sourceBounds names BufferBounds.bounds

private def ports : List RegionName :=
  ["candidate_vadd_3", "candidate_vadd_4", "candidate_vmean", "candidate_vmean_1", "candidate_vmm",
   "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15",
   "candidate_vmul_16", "candidate_vpow_3", "candidate_vpow_4", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21",
   "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_3", "candidate_vto_copy_4", "input0"]

private theorem same_capacity (region : RegionName) (read : region ∈ ports) :
    limits region = mappedLimits region := by
  have checked : ports.all (fun p => decide (limits p = mappedLimits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked region read)

#axiomsClean same_capacity

private theorem part0 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 80 |>.take 8)
      ((SourceLayout.referenceBody shifted).drop 195 |>.take 8) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 80 |>.take 8) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part0
#axiomsClean capacity0

private theorem part1 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 88 |>.take 10)
      ((SourceLayout.referenceBody shifted).drop 203 |>.take 10) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity1 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 88 |>.take 10) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part1
#axiomsClean capacity1

private theorem part2 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 98 |>.take 16)
      ((SourceLayout.referenceBody shifted).drop 213 |>.take 16) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity2 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 98 |>.take 16) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part2
#axiomsClean capacity2

private theorem part3 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 114 |>.take 15)
      ((SourceLayout.referenceBody shifted).drop 229 |>.take 15) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity3 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 114 |>.take 15) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part3
#axiomsClean capacity3

private theorem part4 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 129 |>.take 16)
      ((SourceLayout.referenceBody shifted).drop 244 |>.take 16) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity4 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 129 |>.take 16) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part4
#axiomsClean capacity4

private theorem part5 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 145 |>.take 10)
      ((SourceLayout.referenceBody shifted).drop 260 |>.take 10) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity5 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 145 |>.take 10) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part5
#axiomsClean capacity5

private theorem part6 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 155 |>.take 16)
      ((SourceLayout.referenceBody shifted).drop 270 |>.take 16) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity6 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 155 |>.take 16) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part6
#axiomsClean capacity6

private theorem part7 (shifted : Bool) :
    ProgramCorrespondence names ((SourceLayout.candidateBody shifted).drop 171 |>.take 15)
      ((SourceLayout.referenceBody shifted).drop 286 |>.take 15) := by
  cases shifted <;> prove_reduction_correspondence

private theorem capacity7 (M : Algebra Word) (shifted : Bool) :
    Transfers M limits mappedLimits ((SourceLayout.candidateBody shifted).drop 171 |>.take 15) := by
  cases shifted <;> prove_bound_transfer same_capacity

#axiomsClean part7
#axiomsClean capacity7

private theorem candidate_parts (shifted : Bool) :
    (((SourceLayout.candidateBody shifted).drop 80 |>.take 8)
      ++ ((SourceLayout.candidateBody shifted).drop 88 |>.take 10)
      ++ ((SourceLayout.candidateBody shifted).drop 98 |>.take 16)
      ++ ((SourceLayout.candidateBody shifted).drop 114 |>.take 15)
      ++ ((SourceLayout.candidateBody shifted).drop 129 |>.take 16)
      ++ ((SourceLayout.candidateBody shifted).drop 145 |>.take 10)
      ++ ((SourceLayout.candidateBody shifted).drop 155 |>.take 16)
      ++ ((SourceLayout.candidateBody shifted).drop 171 |>.take 15)) = candidate shifted := by
  cases shifted <;> rfl

private theorem reference_parts (shifted : Bool) :
    (((SourceLayout.referenceBody shifted).drop 195 |>.take 8)
      ++ ((SourceLayout.referenceBody shifted).drop 203 |>.take 10)
      ++ ((SourceLayout.referenceBody shifted).drop 213 |>.take 16)
      ++ ((SourceLayout.referenceBody shifted).drop 229 |>.take 15)
      ++ ((SourceLayout.referenceBody shifted).drop 244 |>.take 16)
      ++ ((SourceLayout.referenceBody shifted).drop 260 |>.take 10)
      ++ ((SourceLayout.referenceBody shifted).drop 270 |>.take 16)
      ++ ((SourceLayout.referenceBody shifted).drop 286 |>.take 15)) = reference shifted := by
  cases shifted <;> rfl

theorem bind (shifted : Bool) :
    ProgramCorrespondence names (candidate shifted) (reference shifted) := by
  rw [← candidate_parts, ← reference_parts]
  exact join (join (join (join (join (join (join (part0 shifted) (part1 shifted)) (part2 shifted)) (part3 shifted)) (part4 shifted)) (part5 shifted)) (part6 shifted)) (part7 shifted)

theorem execute (M : Algebra Word) (shifted : Bool) (s t : State Word)
    (ran : Trace M limits (candidate shifted) (relabel names.symm s) t) :
    Trace M limits (reference shifted) s (relabel names t) := by
  have transfer : Transfers M limits mappedLimits (candidate shifted) := by
    rw [← candidate_parts]
    exact append (append (append (append (append (append (append (capacity0 M shifted) (capacity1 M shifted)) (capacity2 M shifted)) (capacity3 M shifted)) (capacity4 M shifted)) (capacity5 M shifted)) (capacity6 M shifted)) (capacity7 M shifted)
  have safe := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M limits mappedLimits _ transfer _ ran.safe
  obtain ⟨actual, safety⟩ := (bind shifted).transfer M limits s t ran.ran safe
  exact ⟨actual, safety⟩

#axiomsClean candidate_parts
#axiomsClean reference_parts
#axiomsClean bind
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ProjectionCorrespondence

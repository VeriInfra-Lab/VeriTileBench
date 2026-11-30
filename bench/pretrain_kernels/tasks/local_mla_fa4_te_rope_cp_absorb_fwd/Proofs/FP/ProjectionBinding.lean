import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectedRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionBinding

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open ReferenceSource (slice former limits)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 19000000
attribute [local irreducible] Transfers

private def registerTable : List (RegName × RegName) :=
  [("r16_col", "r23_col"),
   ("r16_lane", "r23_lane"),
   ("r16_left", "r23_left"),
   ("r16_right", "r23_right"),
   ("r16_row", "r23_row"),
   ("r16_value", "r23_value"),
   ("r17_value", "r24_value"),
   ("r17_z", "r24_z"),
   ("r18_value", "r25_value"),
   ("r18_z", "r25_z"),
   ("r19_lane", "r26_lane"),
   ("r19_value", "r26_value"),
   ("r19_z", "r26_z"),
   ("r20_value", "r27_value"),
   ("r20_z", "r27_z"),
   ("r21_value", "r28_value"),
   ("r21_z", "r28_z"),
   ("r22_value", "r29_value"),
   ("r22_z", "r29_z"),
   ("r23_col", "r16_col"),
   ("r23_lane", "r16_lane"),
   ("r23_left", "r16_left"),
   ("r23_right", "r16_right"),
   ("r23_row", "r16_row"),
   ("r23_value", "r30_value"),
   ("r23_z", "r30_z"),
   ("r24_value", "r31_value"),
   ("r24_z", "r31_z"),
   ("r25_col", "r32_col"),
   ("r25_lane", "r32_lane"),
   ("r25_left", "r32_left"),
   ("r25_right", "r32_right"),
   ("r25_row", "r32_row"),
   ("r25_value", "r32_value"),
   ("r25_z", "r18_z"),
   ("r26_col", "r33_col"),
   ("r26_lane", "r33_lane"),
   ("r26_left", "r33_left"),
   ("r26_right", "r33_right"),
   ("r26_row", "r33_row"),
   ("r26_value", "r33_value"),
   ("r26_z", "r19_z"),
   ("r27_value", "r34_value"),
   ("r27_z", "r34_z"),
   ("r28_value", "r35_value"),
   ("r28_z", "r35_z"),
   ("r29_lane", "r36_lane"),
   ("r29_value", "r36_value"),
   ("r29_z", "r36_z"),
   ("r30_value", "r37_value"),
   ("r30_z", "r37_z"),
   ("r31_value", "r38_value"),
   ("r31_z", "r38_z"),
   ("r32_col", "r25_col"),
   ("r32_lane", "r25_lane"),
   ("r32_left", "r25_left"),
   ("r32_right", "r25_right"),
   ("r32_row", "r25_row"),
   ("r32_value", "r39_value"),
   ("r32_z", "r39_z"),
   ("r33_col", "r26_col"),
   ("r33_lane", "r19_lane"),
   ("r33_left", "r26_left"),
   ("r33_right", "r26_right"),
   ("r33_row", "r26_row"),
   ("r33_value", "r40_value"),
   ("r33_z", "r40_z"),
   ("r34_value", "r41_value"),
   ("r34_z", "r41_z"),
   ("r35_value", "r21_value"),
   ("r35_z", "r21_z"),
   ("r36_lane", "r29_lane"),
   ("r36_value", "r22_value"),
   ("r36_z", "r22_z"),
   ("r37_value", "r16_value"),
   ("r37_z", "r23_z"),
   ("r38_value", "r17_value"),
   ("r38_z", "r17_z"),
   ("r39_value", "r18_value"),
   ("r39_z", "r32_z"),
   ("r40_value", "r19_value"),
   ("r40_z", "r33_z"),
   ("r41_value", "r20_value"),
   ("r41_z", "r20_z")]

def names : Renaming :=
  ⟨equivalence registerTable (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    Equiv.swap "input0" "candidate_vindex_1"⟩

abbrev before := local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody Bool.true
abbrev after := Kernels.candidate.surfaceBody

private def ports : List RegionName :=
  ["candidate_vadd_3",
   "candidate_vadd_4",
   "candidate_vmean",
   "candidate_vmean_1",
   "candidate_vmm",
   "candidate_vmm_1",
   "candidate_vmm_2",
   "candidate_vmul_13",
   "candidate_vmul_14",
   "candidate_vmul_15",
   "candidate_vmul_16",
   "candidate_vpow_3",
   "candidate_vpow_4",
   "candidate_vrsqrt",
   "candidate_vrsqrt_1",
   "candidate_vto_copy",
   "candidate_vto_copy_1",
   "candidate_vto_copy_2",
   "candidate_vto_copy_20",
   "candidate_vto_copy_21",
   "candidate_vto_copy_22",
   "candidate_vto_copy_23",
   "candidate_vto_copy_3",
   "candidate_vto_copy_4",
   "input0"]

private theorem capacity (reuse : Bool) (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names (limits reuse) r := by
  have all : ports.all (fun p => decide (former p = sourceBounds names (limits reuse) p)) = Bool.true := by
    cases reuse <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem source1 : ProgramCorrespondence names
    (slice before 80 8) (slice after 122 8) := by
  prove_reduction_correspondence

private theorem bounds1 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 80 8) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem source2 : ProgramCorrespondence names
    (slice before 88 15) (slice after 130 15) := by
  prove_reduction_correspondence

private theorem bounds2 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 88 15) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem source3 : ProgramCorrespondence names
    (slice before 103 13) (slice after 145 13) := by
  prove_reduction_correspondence

private theorem bounds3 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 103 13) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem source4 : ProgramCorrespondence names
    (slice before 116 13) (slice after 158 13) := by
  prove_reduction_correspondence

private theorem bounds4 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 116 13) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem source5 : ProgramCorrespondence names
    (slice before 129 16) (slice after 171 16) := by
  prove_reduction_correspondence

private theorem bounds5 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 129 16) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem source6 : ProgramCorrespondence names
    (slice before 145 15) (slice after 187 15) := by
  prove_reduction_correspondence

private theorem bounds6 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 145 15) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem source7 : ProgramCorrespondence names
    (slice before 160 13) (slice after 202 13) := by
  prove_reduction_correspondence

private theorem bounds7 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 160 13) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem source8 : ProgramCorrespondence names
    (slice before 173 13) (slice after 215 13) := by
  prove_reduction_correspondence

private theorem bounds8 (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 173 13) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem join {a b c d : List ComputeStmt}
    (head : ProgramCorrespondence names a b) (tail : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons step rest ih => exact .cons step ih

theorem corresponds (reuse : Bool) : ProgramCorrespondence names
    (slice before 80 106) (slice (ProjectionSource.body reuse) 122 106) := by
  have main : ProgramCorrespondence names (slice before 80 106) (slice after 122 106) :=
    join (source1) (join (source2) (join (source3) (join (source4) (join (source5) (join (source6) (join (source7) (source8)))))))
  cases reuse <;> exact main

theorem bounded (reuse : Bool) (M : Algebra Word) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 80 106) :=
  append (bounds1 reuse M) (append (bounds2 reuse M) (append (bounds3 reuse M) (append (bounds4 reuse M) (append (bounds5 reuse M) (append (bounds6 reuse M) (append (bounds7 reuse M) (bounds8 reuse M)))))))

#axiomsClean corresponds
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionBinding

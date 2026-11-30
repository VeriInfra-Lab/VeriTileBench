import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.Binding

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.SecondScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000
attribute [local irreducible] Transfers

def names : Renaming :=
  ⟨(List.formPerm (["r111_col", "r108_col"] : List RegName))
      |>.trans (List.formPerm (["r111_group", "r108_group"] : List RegName))
      |>.trans (List.formPerm (["r111_lane", "r108_lane"] : List RegName))
      |>.trans (List.formPerm (["r111_left", "r108_left"] : List RegName))
      |>.trans (List.formPerm (["r111_right", "r108_right"] : List RegName))
      |>.trans (List.formPerm (["r111_row", "r108_row"] : List RegName))
      |>.trans (List.formPerm (["r118_z", "r115_z", "r112_z", "r109_z"] : List RegName))
      |>.trans (List.formPerm (["r120_lane", "r117_lane"] : List RegName))
      |>.trans (List.formPerm (["r121_col", "r118_col"] : List RegName))
      |>.trans (List.formPerm (["r121_group", "r118_group"] : List RegName))
      |>.trans (List.formPerm (["r121_lane", "r118_lane"] : List RegName))
      |>.trans (List.formPerm (["r121_left", "r118_left"] : List RegName))
      |>.trans (List.formPerm (["r121_right", "r118_right"] : List RegName))
      |>.trans (List.formPerm (["r121_row", "r118_row"] : List RegName))
      |>.trans (List.formPerm (["r121_value", "r118_value", "r115_value", "r112_value", "r109_value"] : List RegName))
      |>.trans (List.formPerm (["r122_value", "r119_value", "r116_value", "r113_value", "r110_value"] : List RegName))
      |>.trans (List.formPerm (["r122_z", "r119_z", "r116_z", "r113_z", "r110_z"] : List RegName))
      |>.trans (List.formPerm (["r123_value", "r120_value", "r117_value", "r114_value", "r111_value", "r108_value"] : List RegName))
      |>.trans (List.formPerm (["r123_z", "r120_z", "r117_z", "r114_z", "r111_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49"] : List RegionName))⟩

private def ports : List RegionName :=
  ["candidate_vadd_13", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vcat_6", "candidate_vexp_1", "candidate_vgt_5", "candidate_vmasked_fill_7", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30", "candidate_vsub_10", "candidate_vsub_11", "candidate_vsub_9", "candidate_vsum_2", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

private theorem capacity (r : RegionName) (atPort : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r atPort)

private theorem probabilityBinding :
    ProgramCorrespondence names (slice donorBody 574 36) (slice targetBody 560 36) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem probabilityBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 574 36) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem probability (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 574 36) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 560 36) s (relabel names t) :=
  transfer M _ _ s t probabilityBinding (probabilityBounds M) old

#axiomsClean probability

private theorem rowsBinding :
    ProgramCorrespondence names (slice donorBody 610 11) (slice targetBody 596 11) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem rowsBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 610 11) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem rows (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 610 11) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 596 11) s (relabel names t) :=
  transfer M _ _ s t rowsBinding (rowsBounds M) old

#axiomsClean rows

private theorem derivativeBinding :
    ProgramCorrespondence names (slice donorBody 621 14) (slice targetBody 607 14) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem derivativeBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 621 14) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem derivative (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 621 14) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 607 14) s (relabel names t) :=
  transfer M _ _ s t derivativeBinding (derivativeBounds M) old

#axiomsClean derivative

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate
  local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.candidate

private theorem joinSlice (body : List ComputeStmt) (start first second : Nat) :
    slice body start first ++ slice body (start + first) second =
      slice body start (first + second) := by
  simp only [slice, List.take_add, List.drop_drop]

set_option maxHeartbeats 700000 in
private theorem donorLayout :
    slice donorBody 574 36 ++ (slice donorBody 610 11 ++ (slice donorBody 621 14)) = slice donorBody 574 61 := by
  rw [joinSlice donorBody 610 11 14,
    joinSlice donorBody 574 36 25]

set_option maxHeartbeats 700000 in
private theorem targetLayout :
    slice targetBody 560 36 ++ (slice targetBody 596 11 ++ (slice targetBody 607 14)) = slice targetBody 560 61 := by
  rw [joinSlice targetBody 596 11 14,
    joinSlice targetBody 560 36 25]

set_option maxHeartbeats 700000 in
private theorem allBinding :
    ProgramCorrespondence names (slice donorBody 574 61) (slice targetBody 560 61) := by
  rw [← donorLayout, ← targetLayout]
  exact join probabilityBinding (join rowsBinding (derivativeBinding))

set_option maxHeartbeats 700000 in
private theorem allBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 574 61) := by
  rw [← donorLayout]
  exact append (probabilityBounds M) (append (rowsBounds M) ((derivativeBounds M)))

attribute [local irreducible] relabel in
theorem all (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 574 61) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 560 61) s (relabel names t) :=
  transfer M _ _ s t allBinding (allBounds M) old

#axiomsClean all

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.SecondScores

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.Binding

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.SecondKeyValue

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
  ⟨(List.formPerm (["r127_col", "r121_col"] : List RegName))
      |>.trans (List.formPerm (["r127_group", "r121_group"] : List RegName))
      |>.trans (List.formPerm (["r127_lane", "r121_lane"] : List RegName))
      |>.trans (List.formPerm (["r127_left", "r121_left"] : List RegName))
      |>.trans (List.formPerm (["r127_right", "r121_right"] : List RegName))
      |>.trans (List.formPerm (["r127_row", "r121_row"] : List RegName))
      |>.trans (List.formPerm (["r127_value", "r121_value"] : List RegName))
      |>.trans (List.formPerm (["r128_value", "r122_value"] : List RegName))
      |>.trans (List.formPerm (["r128_z", "r122_z"] : List RegName))
      |>.trans (List.formPerm (["r129_value", "r123_value"] : List RegName))
      |>.trans (List.formPerm (["r129_z", "r123_z"] : List RegName))
      |>.trans (List.formPerm (["r130_col", "r124_col"] : List RegName))
      |>.trans (List.formPerm (["r130_group", "r124_group"] : List RegName))
      |>.trans (List.formPerm (["r130_lane", "r124_lane"] : List RegName))
      |>.trans (List.formPerm (["r130_left", "r124_left"] : List RegName))
      |>.trans (List.formPerm (["r130_right", "r124_right"] : List RegName))
      |>.trans (List.formPerm (["r130_row", "r124_row"] : List RegName))
      |>.trans (List.formPerm (["r130_value", "r124_value"] : List RegName))
      |>.trans (List.formPerm (["r131_value", "r125_value"] : List RegName))
      |>.trans (List.formPerm (["r131_z", "r125_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_44", "candidate_vto_copy_45"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_47", "candidate_vto_copy_48"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_50", "candidate_vto_copy_51", "candidate_vto_copy_52"] : List RegionName))⟩

private def ports : List RegionName :=
  ["candidate_vbmm_18", "candidate_vbmm_19", "candidate_vexp_1", "candidate_vmul_30", "candidate_vmul_32", "candidate_vto_copy_44", "candidate_vto_copy_47", "candidate_vto_copy_50", "candidate_vto_copy_51"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

private theorem capacity (r : RegionName) (atPort : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r atPort)

private theorem keyDotBinding :
    ProgramCorrespondence names (slice donorBody 649 4) (slice targetBody 621 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem keyDotBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 649 4) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem keyDot (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 649 4) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 621 4) s (relabel names t) :=
  transfer M _ _ s t keyDotBinding (keyDotBounds M) old

#axiomsClean keyDot

private theorem keyScaleBinding :
    ProgramCorrespondence names (slice donorBody 653 5) (slice targetBody 625 5) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem keyScaleBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 653 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem keyScale (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 653 5) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 625 5) s (relabel names t) :=
  transfer M _ _ s t keyScaleBinding (keyScaleBounds M) old

#axiomsClean keyScale

private theorem keyNarrowBinding :
    ProgramCorrespondence names (slice donorBody 658 5) (slice targetBody 630 5) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem keyNarrowBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 658 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem keyNarrow (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 658 5) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 630 5) s (relabel names t) :=
  transfer M _ _ s t keyNarrowBinding (keyNarrowBounds M) old

#axiomsClean keyNarrow

private theorem valueDotBinding :
    ProgramCorrespondence names (slice donorBody 663 4) (slice targetBody 635 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem valueDotBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 663 4) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem valueDot (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 663 4) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 635 4) s (relabel names t) :=
  transfer M _ _ s t valueDotBinding (valueDotBounds M) old

#axiomsClean valueDot

private theorem valueNarrowBinding :
    ProgramCorrespondence names (slice donorBody 667 5) (slice targetBody 639 5) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem valueNarrowBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 667 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem valueNarrow (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 667 5) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 639 5) s (relabel names t) :=
  transfer M _ _ s t valueNarrowBinding (valueNarrowBounds M) old

#axiomsClean valueNarrow

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate
  local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.candidate

private theorem joinSlice (body : List ComputeStmt) (start first second : Nat) :
    slice body start first ++ slice body (start + first) second =
      slice body start (first + second) := by
  simp only [slice, List.take_add, List.drop_drop]

set_option maxHeartbeats 700000 in
private theorem donorLayout :
    slice donorBody 649 4 ++ (slice donorBody 653 5 ++ (slice donorBody 658 5 ++ (slice donorBody 663 4 ++ (slice donorBody 667 5)))) = slice donorBody 649 23 := by
  rw [joinSlice donorBody 663 4 5,
    joinSlice donorBody 658 5 9,
    joinSlice donorBody 653 5 14,
    joinSlice donorBody 649 4 19]

set_option maxHeartbeats 700000 in
private theorem targetLayout :
    slice targetBody 621 4 ++ (slice targetBody 625 5 ++ (slice targetBody 630 5 ++ (slice targetBody 635 4 ++ (slice targetBody 639 5)))) = slice targetBody 621 23 := by
  rw [joinSlice targetBody 635 4 5,
    joinSlice targetBody 630 5 9,
    joinSlice targetBody 625 5 14,
    joinSlice targetBody 621 4 19]

set_option maxHeartbeats 700000 in
private theorem allBinding :
    ProgramCorrespondence names (slice donorBody 649 23) (slice targetBody 621 23) := by
  rw [← donorLayout, ← targetLayout]
  exact join keyDotBinding (join keyScaleBinding (join keyNarrowBinding (join valueDotBinding (valueNarrowBinding))))

set_option maxHeartbeats 700000 in
private theorem allBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 649 23) := by
  rw [← donorLayout]
  exact append (keyDotBounds M) (append (keyScaleBounds M) (append (keyNarrowBounds M) (append (valueDotBounds M) ((valueNarrowBounds M)))))

attribute [local irreducible] relabel in
theorem all (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 649 23) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 621 23) s (relabel names t) :=
  transfer M _ _ s t allBinding (allBounds M) old

#axiomsClean all

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.SecondKeyValue

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.Binding

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.FirstKey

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
  ⟨(List.formPerm (["r101_col", "r98_col"] : List RegName))
      |>.trans (List.formPerm (["r101_group", "r98_group"] : List RegName))
      |>.trans (List.formPerm (["r101_lane", "r98_lane"] : List RegName))
      |>.trans (List.formPerm (["r101_left", "r98_left"] : List RegName))
      |>.trans (List.formPerm (["r101_right", "r98_right"] : List RegName))
      |>.trans (List.formPerm (["r101_row", "r98_row"] : List RegName))
      |>.trans (List.formPerm (["r101_value", "r98_value"] : List RegName))
      |>.trans (List.formPerm (["r102_value", "r99_value"] : List RegName))
      |>.trans (List.formPerm (["r102_z", "r99_z"] : List RegName))
      |>.trans (List.formPerm (["r103_value", "r100_value"] : List RegName))
      |>.trans (List.formPerm (["r103_z", "r100_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_36", "candidate_vto_copy_37"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_42", "candidate_vto_copy_43"] : List RegionName))⟩

private def ports : List RegionName :=
  ["candidate_vbmm_13", "candidate_vmul_25", "candidate_vmul_27", "candidate_vto_copy_36", "candidate_vto_copy_42"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

private theorem capacity (r : RegionName) (atPort : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r atPort)

private theorem dotBinding :
    ProgramCorrespondence names (slice donorBody 526 4) (slice targetBody 512 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem dotBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 526 4) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem dot (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 526 4) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 512 4) s (relabel names t) :=
  transfer M _ _ s t dotBinding (dotBounds M) old

#axiomsClean dot

private theorem scaleBinding :
    ProgramCorrespondence names (slice donorBody 530 5) (slice targetBody 516 5) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem scaleBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 530 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem scale (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 530 5) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 516 5) s (relabel names t) :=
  transfer M _ _ s t scaleBinding (scaleBounds M) old

#axiomsClean scale

private theorem narrowBinding :
    ProgramCorrespondence names (slice donorBody 535 5) (slice targetBody 521 5) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem narrowBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 535 5) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem narrow (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 535 5) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 521 5) s (relabel names t) :=
  transfer M _ _ s t narrowBinding (narrowBounds M) old

#axiomsClean narrow

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate
  local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.candidate

private theorem joinSlice (body : List ComputeStmt) (start first second : Nat) :
    slice body start first ++ slice body (start + first) second =
      slice body start (first + second) := by
  simp only [slice, List.take_add, List.drop_drop]

private theorem donorLayout :
    slice donorBody 526 4 ++ (slice donorBody 530 5 ++ slice donorBody 535 5) =
      slice donorBody 526 14 := by
  rw [joinSlice donorBody 530 5 5, joinSlice donorBody 526 4 10]

private theorem targetLayout :
    slice targetBody 512 4 ++ (slice targetBody 516 5 ++ slice targetBody 521 5) =
      slice targetBody 512 14 := by
  rw [joinSlice targetBody 516 5 5, joinSlice targetBody 512 4 10]

theorem all (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 526 14) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 512 14) s (relabel names t) := by
  have binding : ProgramCorrespondence names (slice donorBody 526 14) (slice targetBody 512 14) := by
    rw [← donorLayout, ← targetLayout]
    exact join dotBinding (join scaleBinding narrowBinding)
  have bounds : Transfers M former (sourceBounds names limits) (slice donorBody 526 14) := by
    rw [← donorLayout]
    exact append (dotBounds M) (append (scaleBounds M) (narrowBounds M))
  exact transfer M _ _ s t binding bounds old

#axiomsClean all
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.FirstKey

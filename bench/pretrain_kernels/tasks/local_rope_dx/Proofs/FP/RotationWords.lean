import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.MaskedCells
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
noncomputable section
set_option maxHeartbeats 9000000

theorem upper_index_low (n : Nat) (h : n%128<64) :
    (n%128+64)%128=n%128%64+64 := by omega

theorem lower_index_high (n : Nat) (h : 64≤n%128) :
    (n%128-64)%64=n%128%64 := by omega

private theorem reference_high_normalized (s : State Word) (n : Nat) :
    referenceHigh s n =
      if (inputCoordinates n).2.2.2.val<64 then store16 plus16
      else (s.mem "vneg_2" (inputHalf (halfWidth (inputCoordinates n)))).read .bf16 := by
  unfold referenceHigh inputCoordinates inputHalf halfWidth
  dsimp only
  by_cases h : n%128<64
  · rw [if_neg (Nat.not_le_of_lt h),if_pos h]
  · rw [if_pos (Nat.le_of_not_lt h),if_neg h,lower_index_high n (Nat.le_of_not_lt h)]

private theorem reference_low_normalized (s : State Word) (n : Nat) :
    referenceLow s n =
      if (inputCoordinates n).2.2.2.val<64 then
        (s.mem "vmul_9" (inputLayout (upperHalf (halfWidth (inputCoordinates n))))).read .bf16
      else store16 plus16 := by
  unfold referenceLow inputCoordinates inputLayout upperHalf halfWidth
  dsimp only
  by_cases h : n%128<64
  · rw [if_pos h,if_pos h,upper_index_low n h,← Nat.add_assoc]
  · simp only [if_neg h]

private theorem candidate_rotation_normalized (s : State Word) (n : Nat) :
    candidateRotation s n =
      if (positionCoordinates n).2.2.2.val<64 then
        (s.mem "candidate_vmul_7" (positionLayout (upperHalf (halfWidth (positionCoordinates n))))).read .bf16
      else (s.mem "candidate_vneg_1" (positionHalf (halfWidth (positionCoordinates n)))).read .bf16 := by
  unfold candidateRotation positionCoordinates positionLayout positionHalf upperHalf halfWidth
  dsimp only
  by_cases h : n%128<64
  · rw [if_pos h,if_pos h,upper_index_low n h,← Nat.add_assoc]
  · rw [if_neg h,if_neg h,lower_index_high n (Nat.le_of_not_lt h)]

/-- The reference masked slices form the same rotated word as the candidate,
followed in the reference by an actual FP16-width positive-zero addition. -/
theorem padding_of_rotated_word (high low candidate : State Word) (i : Coordinate)
    (products : ∀ j : Coordinate,
      low.mem "vmul_9" (inputLayout j)=candidate.mem "candidate_vmul_7" (positionLayout j))
    (negated : ∀ j : HalfCoordinate,
      high.mem "vneg_2" (inputHalf j)=candidate.mem "candidate_vneg_1" (positionHalf j)) :
    bfAdd (referenceHigh high (inputLayout i)).bf (referenceLow low (inputLayout i)).bf =
      bfAdd zero (candidateRotation candidate (positionLayout i)).bf := by
  rw [reference_high_normalized,reference_low_normalized,candidate_rotation_normalized,input_coordinates,position_coordinates]
  by_cases h : i.2.2.2.val<64
  · simp only [if_pos h,products]
    rfl
  · simp only [if_neg h,negated]
    exact FP.ScalarOpsLaws.add_comm _ _ _

#axiomsClean padding_of_rotated_word
end
end VeriTile.Triton.FP.RopeLayout.Gradient

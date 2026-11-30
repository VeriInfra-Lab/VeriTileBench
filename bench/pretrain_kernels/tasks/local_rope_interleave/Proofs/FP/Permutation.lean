import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.PermutationPrefix
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

private def gatherAddress (j : Nat) (selector : Int) : Nat :=
  Int.toNat ((j:Int)/128%128*4096+(j:Int)/262144%2*2048+(j:Int)/16384%16*128+
    (selector-(if selector<0 then -(128*((-selector)/128)) else 128*(selector/128))))

private theorem gather_address_at (j : Nat) (i : HalfCoordinate) (high : Bool)
    (coords : inputCoordinates j=outputLane i high) :
    gatherAddress j ((lane i high).2.2.2.val : Int) = positionLayout (lane i high) := by
  let col := (lane i high).2.2.2.val
  have fit : col<128 := (lane i high).2.2.2.isLt
  have nonneg : ¬(col : Int)<0 := not_lt_of_ge (Int.natCast_nonneg _)
  have remainder : (col : Int)/128=0 := by omega
  have pIndex : j/128%128=i.2.2.1.val := congrArg (fun k : Coordinate=>k.2.2.1.val) coords |>.trans (by cases high <;> rfl)
  have bIndex : j/262144%2=i.1.val := congrArg (fun k : Coordinate=>k.1.val) coords |>.trans (by cases high <;> rfl)
  have hIndex : j/16384%16=i.2.1.val := congrArg (fun k : Coordinate=>k.2.1.val) coords |>.trans (by cases high <;> rfl)
  change (Int.toNat ((j:Int)/128%128*4096+(j:Int)/262144%2*2048+(j:Int)/16384%16*128+
    ((col:Int)-(if (col:Int)<0 then -(128*((-(col:Int))/128)) else 128*((col:Int)/128))))) = _
  simp only [if_neg nonneg,remainder,mul_zero,sub_zero]
  change j/128%128*4096+j/262144%2*2048+j/16384%16*128+col = _
  rw [pIndex,bIndex,hIndex]
  rfl

private theorem candidate_gather_at (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows) :
    (runCandidate19 (tailRest rest) rows s).val.mem "candidate_vindex" j.val =
      Cell.mk .bf16 ((s.mem "candidate_vcat_1"
        (gatherAddress j.val ((s.mem "candidate_vcat" (j.val%128)).read .int))).read .bf16) := by
  simp only [runCandidate19]
  rw [PointwiseScratch.dense_at rows "candidate_vindex" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,cast_bfloat]
  rfl

attribute [local irreducible] runCandidate19 in
theorem candidate_gather19 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : HalfCoordinate) (high : Bool)
    (inside : inputLayout (outputLane i high)<rows) (perm : CorrectPermutation s) :
    (runCandidate19 (tailRest rest) rows s).val.mem "candidate_vindex" (inputLayout (outputLane i high)) =
      Cell.mk .bf16 ((s.mem "candidate_vcat_1" (positionLayout (lane i high))).read .bf16) := by
  let j : Fin rows := ⟨inputLayout (outputLane i high),inside⟩
  refine (candidate_gather_at rest rows s j).trans ?_
  have coords : inputCoordinates j.val=outputLane i high := input_coordinates _
  have col : j.val%128=(outputLane i high).2.2.2.val :=
    congrArg (fun k : Coordinate=>k.2.2.2.val) coords
  have read := perm (j.val%128) (Nat.mod_lt _ (by decide))
  change Cell.mk .bf16 ((s.mem "candidate_vcat_1"
    (gatherAddress j.val ((s.mem "candidate_vcat" (j.val%128)).read .int))).read .bf16) = _
  rw [read,col,permuted_output_lane,gather_address_at j.val i high coords]

#axiomsClean candidate_gather19
end
end VeriTile.Triton.FP.RopeLayout.Interleave

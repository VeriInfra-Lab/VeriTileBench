import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage16
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage17
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem candidate_stack15 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : HalfCoordinate) (odd : Bool)
    (inside : positionLayout (lane i odd)<rows) :
    bfRead (runCandidate15 (tailRest rest) rows s).val "candidate_vstack" (positionLayout (lane i odd)) =
      if odd then bfRead s "input0" (inputLayout (lane i Bool.false))
      else bfRead s "candidate_vneg" (positionHalf i) := by
  unfold bfRead
  simp only [runCandidate15]
  rw [PointwiseScratch.dense_at rows "candidate_vstack" _ _ _ inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,cast_bfloat]
  have coords := position_coordinates (lane i odd)
  have extractPosition := congrArg (fun x : Coordinate=>x.2.2.1.val*2048+x.1.val*1024+x.2.1.val*64) coords
  have extractInput := congrArg (fun x : Coordinate=>x.1.val*262144+x.2.1.val*16384+x.2.2.1.val*128) coords
  have column := half_of_lane i odd
  have half : (positionLayout (lane i odd))/2%64=i.2.2.2.val := by
    have r := column.1
    dsimp only [positionLayout,lane] at r ⊢
    omega
  have parityIndex : (positionLayout (lane i odd))%2=parity odd := by
    have r := column.2
    dsimp only [positionLayout,lane] at r ⊢
    omega
  dsimp only [positionCoordinates,Prod.fst,Prod.snd,Fin.val_mk] at extractPosition extractInput
  rw [half,parityIndex]
  cases odd
  · simp only [parity,Bool.false_eq_true,if_false,Nat.zero_lt_one,if_true]
    rw [extractPosition]
    rfl
  · simp only [parity,Bool.true_eq,if_true,lt_self_iff_false,if_false]
    rw [extractInput,input_interleave_even]
    rfl

theorem candidate_sine16 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Coordinate)
    (inside : positionLayout i<rows) :
    (runCandidate16 (tailRest rest) rows s).val.mem "candidate_vmul_6" (positionLayout i) =
      bfCell (FP.mul .ieeeValue (bfRead s "candidate_vstack" (positionLayout i))
        (bfRead s "candidate_vto_copy_3" (phaseIndex i))) := by
  simp only [runCandidate16]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_6" _ _ _ inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    cast_bfloat,mul_bfloat]
  have parts := position_coordinates i
  let z := positionLayout i
  have fit : z<524288 := positionLayout_bound i
  have k : z/4096%128*4096+z/2048%2*2048+z/128%16*128+z%128=z :=
    position_index z fit
  have ph := congrArg phaseIndex parts
  dsimp only [positionCoordinates,phaseIndex] at ph
  have reconstruct :
    (positionLayout i/4096%128)*4096+(positionLayout i/2048%2)*2048+(positionLayout i/128%16)*128+
      (((positionLayout i)/2)%64)*2+(positionLayout i)%2=positionLayout i := by change _ = z; omega
  rw [k,reconstruct,ph]
  rfl

#axiomsClean candidate_stack15
#axiomsClean candidate_sine16
end
end VeriTile.Triton.FP.RopeLayout.Interleave

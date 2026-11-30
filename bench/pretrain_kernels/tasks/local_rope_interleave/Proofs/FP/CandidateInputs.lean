import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Tail14
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage15
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9800000
set_option linter.unusedSimpArgs false

theorem candidate13_exact : candidate13=Forward.candidate13 := rfl

theorem candidate_mul13 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Coordinate)
    (inside : positionLayout i<rows) :
    (Forward.runCandidate13 (tailRest rest) rows s).val.mem "candidate_vmul_5" (positionLayout i) =
      bfCell (FP.mul .ieeeValue (bfRead s "input0" (inputLayout i))
        (bfRead s "candidate_vto_copy_2" (phaseIndex i))) := by
  simp only [Forward.runCandidate13]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_5" _ _ _ inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    cast_bfloat,mul_bfloat]
  have coords := position_coordinates i
  have read0 := congrArg inputLayout coords
  have read1 := congrArg phaseIndex coords
  dsimp only [positionCoordinates,inputLayout,phaseIndex] at read0 read1
  rw [read0,read1]
  rfl

theorem candidate_neg14 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : HalfCoordinate)
    (inside : positionHalf i<rows) :
    (runCandidate14 (tailRest rest) rows s).val.mem "candidate_vneg" (positionHalf i) =
      bfCell (bfRead s "input0" (inputLayout (lane i Bool.true))).neg := by
  simp only [runCandidate14]
  rw [PointwiseScratch.dense_at rows "candidate_vneg" _ _ _ inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    cast_bfloat,neg_bfloat,input_interleave_odd]
  have read0 := congrArg (fun k : HalfCoordinate => inputLayout (lane k Bool.true))
    (positionHalf_coordinates i)
  simp only [input_interleave_odd,positionHalfCoordinates] at read0
  rw [read0]
  rfl

#axiomsClean candidate_mul13
#axiomsClean candidate_neg14

end
end VeriTile.Triton.FP.RopeLayout.Interleave

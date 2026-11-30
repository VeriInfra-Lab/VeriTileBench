import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage18
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9800000
set_option linter.unusedSimpArgs false

theorem candidate_add17 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Coordinate)
    (inside : positionLayout i<rows) :
    (runCandidate17 (tailRest rest) rows s).val.mem "candidate_vadd" (positionLayout i) =
      bfCell (FP.add .ieeeValue (bfRead s "candidate_vmul_5" (positionLayout i)) (bfRead s "candidate_vmul_6" (positionLayout i))) := by
  simp only [runCandidate17]
  rw [PointwiseScratch.dense_at rows "candidate_vadd" _ _ _ inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,cast_bfloat,add_bfloat]
  let z := positionLayout i
  have k : z/4096%128*4096+z/2048%2*2048+z/128%16*128+z%128=z := position_index z (positionLayout_bound i)
  rw [k]
  rfl

#axiomsClean candidate_add17

end
end VeriTile.Triton.FP.RopeLayout.Interleave

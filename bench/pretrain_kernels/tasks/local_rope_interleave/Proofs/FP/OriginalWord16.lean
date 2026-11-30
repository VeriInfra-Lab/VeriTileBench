import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage16
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9800000
set_option linter.unusedSimpArgs false

theorem original_sub16 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : HalfCoordinate)
    (inside : inputHalf i<rows) :
    (runOriginal16 (tailRest rest) rows s).val.mem "vsub" (inputHalf i) =
      bfCell (FP.sub .ieeeValue (bfRead s "vmul_5" (inputHalf i)) (bfRead s "vmul_6" (inputHalf i))) := by
  simp only [runOriginal16]
  rw [PointwiseScratch.dense_at rows "vsub" _ _ _ inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,cast_bfloat,sub_bfloat]
  let z := inputHalf i
  have k : z/131072%2*131072+z/8192%16*8192+z/64%128*64+z%64=z := inputHalf_index z (inputHalf_bound i)
  rw [k]
  rfl

#axiomsClean original_sub16

end
end VeriTile.Triton.FP.RopeLayout.Interleave

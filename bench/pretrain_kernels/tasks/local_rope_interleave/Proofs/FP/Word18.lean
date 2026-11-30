import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage18
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9800000
set_option linter.unusedSimpArgs false

theorem original_mul18 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : HalfCoordinate)
    (inside : inputHalf i<rows) :
    (runOriginal18 (tailRest rest) rows s).val.mem "vmul_8" (inputHalf i) =
      bfCell (FP.mul .ieeeValue (bfRead s "input0" (inputLayout (lane i Bool.false)))
        (bfRead s "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false))) := by
  simp only [runOriginal18]
  rw [PointwiseScratch.dense_at rows "vmul_8" _ _ _ inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    cast_bfloat,mul_bfloat]
  have coordinates := inputHalf_coordinates i
  have fullTileOffset := congrArg (fun x : HalfCoordinate=>inputLayout (lane x Bool.false)) coordinates
  have phase := congrArg (fun x : HalfCoordinate=>oldPhaseAddr x.2.2.1 x.2.2.2 Bool.false) coordinates
  dsimp only [inputHalfCoordinates,oldPhaseAddr,inputLayout,lane,parity] at fullTileOffset phase
  unfold bfRead bfCell
  simp only [if_false,if_true,Bool.true_eq,Bool.false_eq_true,Nat.add_zero,Nat.mul_comm 2] at fullTileOffset phase ⊢
  rw [fullTileOffset,phase]
  simp only [inputLayout,lane,parity,oldPhaseAddr,Prod.fst,Prod.snd,Fin.val_mk,
    Bool.true_eq,Bool.false_eq_true,if_true,if_false,Nat.add_zero,Nat.mul_comm 2,Nat.add_assoc]

#axiomsClean original_mul18

end
end VeriTile.Triton.FP.RopeLayout.Interleave

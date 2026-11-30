import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution04

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2200

theorem scalarCellOriginal17 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .bf16) (b : FP.Value .bf16)
    (atA : (s.mem "vmm_4" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (i.val % 2048)))).read .bf16=value16 a) (atB : (s.mem "vmm_5" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (i.val % 2048)))).read .bf16=value16 b) :
    (execOriginal17 (witnessRest rest) n s).val.mem "vadd" i.val=Cell.mk .bf16 (value16 (FP.add .ieeeValue a b)) := by
  simp only [execOriginal17]
  rw [PointwiseScratch.dense_at n "vadd" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA ,atB]

  all_goals rfl

#axiomsClean scalarCellOriginal17

theorem scalarCellOriginal18 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .bf16)
    (atA : (s.mem "vadd" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (i.val % 2048)))).read .bf16=value16 a) :
    (execOriginal18 (witnessRest rest) n s).val.mem "out" i.val=Cell.mk .bf16 (value16 a) := by
  simp only [execOriginal18]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA]

  all_goals rfl

#axiomsClean scalarCellOriginal18

end
end VeriTile.Triton.FP.MLPBackwardDX

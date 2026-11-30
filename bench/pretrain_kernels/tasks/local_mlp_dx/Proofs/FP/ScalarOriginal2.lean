import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution02

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2200

theorem scalarCellOriginal9 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .bf16)
    (atA : (s.mem "vmm_3" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .bf16=value16 a) :
    (execOriginal9 (witnessRest rest) n s).val.mem "vto_copy_3" i.val=Cell.mk .real (value32 (widen a)) := by
  simp only [execOriginal9]
  rw [PointwiseScratch.dense_at n "vto_copy_3" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA]

  all_goals rfl

#axiomsClean scalarCellOriginal9

theorem scalarCellOriginal10 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .fp32) (b : FP.Value .fp32)
    (atA : (s.mem "vto_copy_3" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 a) (atB : (s.mem "vsilu" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 b) :
    (execOriginal10 (witnessRest rest) n s).val.mem "vmul_4" i.val=Cell.mk .real (value32 (FP.mul .ieeeValue a b)) := by
  simp only [execOriginal10]
  rw [PointwiseScratch.dense_at n "vmul_4" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA ,atB]

  all_goals rfl

#axiomsClean scalarCellOriginal10

theorem scalarCellOriginal11 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .fp32) (b : FP.Value .fp32)
    (atA : (s.mem "vto_copy_3" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 a) (atB : (s.mem "vto_copy_1" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 b) :
    (execOriginal11 (witnessRest rest) n s).val.mem "vmul_5" i.val=Cell.mk .real (value32 (FP.mul .ieeeValue a b)) := by
  simp only [execOriginal11]
  rw [PointwiseScratch.dense_at n "vmul_5" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA ,atB]

  all_goals rfl

#axiomsClean scalarCellOriginal11

end
end VeriTile.Triton.FP.MLPBackwardDX

import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution11

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2200

theorem scalarCellCandidate5 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .bf16)
    (atA : (s.mem "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144)))).read .bf16=value16 a) :
    (execCandidate5 (witnessRest rest) n s).val.mem "candidate_vto_copy" i.val=Cell.mk .real (value32 (widen a)) := by
  simp only [execCandidate5]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA]

  all_goals rfl

#axiomsClean scalarCellCandidate5

theorem scalarCellCandidate6 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .fp32) (sigma : FP.Value .fp32)
    (atA : (s.mem "candidate_vto_copy" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))).read .real=value32 a) (sigmoid : ∀ p : Option ComputeDType, (profile (witnessRest rest)).unary p .sigmoid (value32 a)=value32 sigma) :
    (execCandidate6 (witnessRest rest) n s).val.mem "candidate_vsilu" i.val=Cell.mk .real (value32 (FP.mul .ieeeValue a sigma)) := by
  simp only [execCandidate6]
  rw [PointwiseScratch.dense_at n "candidate_vsilu" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA ,sigmoid]

  all_goals rfl

#axiomsClean scalarCellCandidate6

theorem scalarCellCandidate7 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (a : FP.Value .bf16)
    (atA : (s.mem "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144) + 6144))).read .bf16=value16 a) :
    (execCandidate7 (witnessRest rest) n s).val.mem "candidate_vto_copy_1" i.val=Cell.mk .real (value32 (widen a)) := by
  simp only [execCandidate7]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_1" _ _ _ i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,TileShape.dropInsertedIndex,atA]

  all_goals rfl

#axiomsClean scalarCellCandidate7

end
end VeriTile.Triton.FP.MLPBackwardDX

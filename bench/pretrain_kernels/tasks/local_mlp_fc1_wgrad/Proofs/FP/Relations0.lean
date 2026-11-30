import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution00
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution10

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem sameStage0 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "parameter0" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)))=right.mem "parameter0" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))))
    (i : Fin (rows)) :
    (execOriginal0 rest rows left).val.mem "vmul" i.val =
      (execCandidate0 rest rows right).val.mem "candidate_vmul" i.val := by
  simp only [execOriginal0,execCandidate0]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vmul" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage0

theorem sameStage1 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "parameter1" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)))=right.mem "parameter1" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))))
    (i : Fin (rows)) :
    (execOriginal1 rest rows left).val.mem "vmul_1" i.val =
      (execCandidate1 rest rows right).val.mem "candidate_vmul_1" i.val := by
  simp only [execOriginal1,execCandidate1]
  rw [PointwiseScratch.dense_at rows "vmul_1" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vmul_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage1

theorem sameStage2 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144)))=right.mem "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))))
    (i : Fin (rows)) :
    (execOriginal2 rest rows left).val.mem "vmul_2" i.val =
      (execCandidate2 rest rows right).val.mem "candidate_vmul_2" i.val := by
  simp only [execOriginal2,execCandidate2]
  rw [PointwiseScratch.dense_at rows "vmul_2" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vmul_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage2

end
end VeriTile.Triton.FP.MLPBackwardFC1

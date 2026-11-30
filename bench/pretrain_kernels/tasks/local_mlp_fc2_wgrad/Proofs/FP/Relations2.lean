import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Proofs.FP.OriginalExecution2
import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Proofs.FP.CandidateExecution2

namespace VeriTile.Triton.FP.MLPConcatWgrad
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem sameStage8 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vmul_3" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vmul_3" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))))
    (i : Fin (rows)) :
    (execOriginal8 rest rows left).val.mem "vto_copy_2" i.val =
      (execCandidate8 rest rows right).val.mem "candidate_vto_copy_2" i.val := by
  simp only [execOriginal8,execCandidate8]
  rw [PointwiseScratch.dense_at rows "vto_copy_2" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vto_copy_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage8

theorem sameStage9 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀  (i : Fin rows) (j : Fin 256), left.mem "input1" (((((((j.val * 2048) + i.val) / 262144) % 2) * 262144) + (((((j.val * 2048) + i.val) / 2048) % 128) * 2048) + (((j.val * 2048) + i.val) % 2048)))=right.mem "input1" (((((((j.val * 2048) + i.val) / 262144) % 2) * 262144) + (((((j.val * 2048) + i.val) / 2048) % 128) * 2048) + (((j.val * 2048) + i.val) % 2048))))
    (read1 : ∀  (i : Fin 256) (j : Fin 6144), left.mem "vto_copy_2" (((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (((i.val * 6144) + j.val) % 6144)))=right.mem "candidate_vto_copy_2" (((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (((i.val * 6144) + j.val) % 6144))))
    (i : Fin (rows * 6144)) :
    (execOriginal9 rest rows left).val.mem "vmm_3" i.val =
      (execCandidate9 rest rows right).val.mem "candidate_vmm_2" i.val := by
  simp only [execOriginal9,execCandidate9]
  rw [DenseTile.matrix_at_explicit rows 6144 "vmm_3" _ _ i.val i.isLt, DenseTile.matrix_at_explicit rows 6144 "candidate_vmm_2" _ _ i.val i.isLt]
  simp only [Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right] at read0 read1
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0,read1]

#axiomsClean sameStage9

theorem sameStageRun9 (rest : Algebra Carrier) (rows : Nat) (left right afterLeft afterRight : State Carrier)
    (leftRun : run (profile rest) (stageOriginal9 rows).surfaceBody left=some afterLeft)
    (rightRun : run (profile rest) (stageCandidate9 rows).surfaceBody right=some afterRight)
    (read0 : ∀  (i : Fin rows) (j : Fin 256), left.mem "input1" (((((((j.val * 2048) + i.val) / 262144) % 2) * 262144) + (((((j.val * 2048) + i.val) / 2048) % 128) * 2048) + (((j.val * 2048) + i.val) % 2048)))=right.mem "input1" (((((((j.val * 2048) + i.val) / 262144) % 2) * 262144) + (((((j.val * 2048) + i.val) / 2048) % 128) * 2048) + (((j.val * 2048) + i.val) % 2048))))
    (read1 : ∀  (i : Fin 256) (j : Fin 6144), left.mem "vto_copy_2" (((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (((i.val * 6144) + j.val) % 6144)))=right.mem "candidate_vto_copy_2" (((((((i.val * 6144) + j.val) / 786432) % 2) * 786432) + (((((i.val * 6144) + j.val) / 6144) % 128) * 6144) + (((i.val * 6144) + j.val) % 6144))))
    (i : Fin (rows * 6144)) :
    afterLeft.mem "vmm_3" i.val=afterRight.mem "candidate_vmm_2" i.val := by
  have leftSame : afterLeft=(execOriginal9 rest rows left).val :=
    Option.some.inj (leftRun.symm.trans (execOriginal9 rest rows left).property)
  have rightSame : afterRight=(execCandidate9 rest rows right).val :=
    Option.some.inj (rightRun.symm.trans (execCandidate9 rest rows right).property)
  rw [leftSame,rightSame]
  exact sameStage9 rest rows left right read0 read1 i

#axiomsClean sameStageRun9

theorem sameStage10 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vmm_3" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144)))=right.mem "candidate_vmm_2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144))))
    (i : Fin (rows)) :
    (execOriginal10 rest rows left).val.mem "out" i.val =
      (execCandidate10 rest rows right).val.mem "out" i.val := by
  simp only [execOriginal10,execCandidate10]
  rw [PointwiseScratch.dense_at rows "out" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "out" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage10

end
end VeriTile.Triton.FP.MLPConcatWgrad

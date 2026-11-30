import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution01
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution11
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution12

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem sameStage5 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vmm" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144))))
    (i : Fin (rows)) :
    (execOriginal5 rest rows left).val.mem "vto_copy" i.val =
      (execCandidate5 rest rows right).val.mem "candidate_vto_copy" i.val := by
  simp only [execOriginal5,execCandidate5]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage5

theorem sameStage6 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vmm_1" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144) + 6144)))
    (i : Fin (rows)) :
    (execOriginal6 rest rows left).val.mem "vto_copy_1" i.val =
      (execCandidate7 rest rows right).val.mem "candidate_vto_copy_1" i.val := by
  simp only [execOriginal6,execCandidate7]
  rw [PointwiseScratch.dense_at rows "vto_copy_1" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vto_copy_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage6

theorem sameStage7 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀  (i : Fin rows) (j : Fin 2048), left.mem "input1" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048)))=right.mem "input1" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048))))
    (read1 : ∀  (i : Fin 2048) (j : Fin 6144), left.mem "vmul_2" ((((i.val % 2048) * 6144) + (j.val % 6144)))=right.mem "candidate_vmul_2" ((((i.val % 2048) * 6144) + (j.val % 6144))))
    (i : Fin (rows * 6144)) :
    (execOriginal7 rest rows left).val.mem "vmm_3" i.val =
      (execCandidate8 rest rows right).val.mem "candidate_vmm_2" i.val := by
  simp only [execOriginal7,execCandidate8]
  rw [DenseTile.matrix_at_explicit rows 6144 "vmm_3" _ _ i.val i.isLt, DenseTile.matrix_at_explicit rows 6144 "candidate_vmm_2" _ _ i.val i.isLt]
  simp only [Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right] at read0 read1
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0,read1]

#axiomsClean sameStage7

theorem sameStageRun7 (rest : Algebra Carrier) (rows : Nat) (left right afterLeft afterRight : State Carrier)
    (leftRun : run (profile rest) (stageOriginal7 rows).surfaceBody left=some afterLeft)
    (rightRun : run (profile rest) (stageCandidate8 rows).surfaceBody right=some afterRight)
    (read0 : ∀  (i : Fin rows) (j : Fin 2048), left.mem "input1" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048)))=right.mem "input1" (((((((i.val * 2048) + j.val) / 262144) % 2) * 262144) + (((((i.val * 2048) + j.val) / 2048) % 128) * 2048) + (((i.val * 2048) + j.val) % 2048))))
    (read1 : ∀  (i : Fin 2048) (j : Fin 6144), left.mem "vmul_2" ((((i.val % 2048) * 6144) + (j.val % 6144)))=right.mem "candidate_vmul_2" ((((i.val % 2048) * 6144) + (j.val % 6144))))
    (i : Fin (rows * 6144)) :
    afterLeft.mem "vmm_3" i.val=afterRight.mem "candidate_vmm_2" i.val := by
  have leftSame : afterLeft=(execOriginal7 rest rows left).val :=
    Option.some.inj (leftRun.symm.trans (execOriginal7 rest rows left).property)
  have rightSame : afterRight=(execCandidate8 rest rows right).val :=
    Option.some.inj (rightRun.symm.trans (execCandidate8 rest rows right).property)
  rw [leftSame,rightSame]
  exact sameStage7 rest rows left right read0 read1 i

#axiomsClean sameStageRun7

end
end VeriTile.Triton.FP.MLPBackwardFC1

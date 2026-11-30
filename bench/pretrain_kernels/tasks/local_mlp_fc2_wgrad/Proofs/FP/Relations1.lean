import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Proofs.FP.OriginalExecution1
import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Proofs.FP.CandidateExecution1

namespace VeriTile.Triton.FP.MLPConcatWgrad
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem sameStage4 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vmm" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144))))
    (i : Fin (rows)) :
    (execOriginal4 rest rows left).val.mem "vto_copy" i.val =
      (execCandidate4 rest rows right).val.mem "candidate_vto_copy" i.val := by
  simp only [execOriginal4,execCandidate4]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage4

theorem sameStage5 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vto_copy" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vto_copy" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))))
    (i : Fin (rows)) :
    (execOriginal5 rest rows left).val.mem "vsilu" i.val =
      (execCandidate5 rest rows right).val.mem "candidate_vsilu" i.val := by
  simp only [execOriginal5,execCandidate5]
  rw [PointwiseScratch.dense_at rows "vsilu" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vsilu" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage5

theorem sameStage6 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vmm_1" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vmm" (((((i.val / 786432) % 2) * 1572864) + (((i.val / 6144) % 128) * 12288) + (i.val % 6144) + 6144)))
    (i : Fin (rows)) :
    (execOriginal6 rest rows left).val.mem "vto_copy_1" i.val =
      (execCandidate6 rest rows right).val.mem "candidate_vto_copy_1" i.val := by
  simp only [execOriginal6,execCandidate6]
  rw [PointwiseScratch.dense_at rows "vto_copy_1" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vto_copy_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage6

theorem sameStage7 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vsilu" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vsilu" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))))
    (read1 : ∀ (i : Fin rows), left.mem "vto_copy_1" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144)))=right.mem "candidate_vto_copy_1" (((((i.val / 786432) % 2) * 786432) + (((i.val / 6144) % 128) * 6144) + (i.val % 6144))))
    (i : Fin (rows)) :
    (execOriginal7 rest rows left).val.mem "vmul_3" i.val =
      (execCandidate7 rest rows right).val.mem "candidate_vmul_3" i.val := by
  simp only [execOriginal7,execCandidate7]
  rw [PointwiseScratch.dense_at rows "vmul_3" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "candidate_vmul_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0,read1]

#axiomsClean sameStage7

end
end VeriTile.Triton.FP.MLPConcatWgrad

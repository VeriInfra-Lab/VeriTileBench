import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution10

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 8500

theorem weightCellCandidate0 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (word : FP.Value .bf16)
    (atInput : (s.mem "parameter0" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)))).read .bf16 = value16 word) :
    (execCandidate0 (witnessRest rest) n s).val.mem "candidate_vmul" i.val=Cell.mk .bf16 (value16 (weigh word)) := by
  simp only [execCandidate0]
  rw [PointwiseScratch.dense_at n "candidate_vmul" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,ofFloat,toFloat,atInput]
  exact congrArg (Cell.mk .bf16) (scaled_words rest word)

#axiomsClean weightCellCandidate0

theorem weightCellCandidate1 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (word : FP.Value .bf16)
    (atInput : (s.mem "parameter1" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)))).read .bf16 = value16 word) :
    (execCandidate1 (witnessRest rest) n s).val.mem "candidate_vmul_1" i.val=Cell.mk .bf16 (value16 (weigh word)) := by
  simp only [execCandidate1]
  rw [PointwiseScratch.dense_at n "candidate_vmul_1" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,ofFloat,toFloat,atInput]
  exact congrArg (Cell.mk .bf16) (scaled_words rest word)

#axiomsClean weightCellCandidate1

theorem weightCellCandidate2 (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (i : Fin n) (word : FP.Value .bf16)
    (atInput : (s.mem "parameter2" (((((i.val / 6144) % 2048) * 6144) + (i.val % 6144)))).read .bf16 = value16 word) :
    (execCandidate2 (witnessRest rest) n s).val.mem "candidate_vmul_2" i.val=Cell.mk .bf16 (value16 (weigh word)) := by
  simp only [execCandidate2]
  rw [PointwiseScratch.dense_at n "candidate_vmul_2" _ _ _ i.isLt]
  simp only [integralMod,integralFloorDiv,ofFloat,toFloat,atInput]
  exact congrArg (Cell.mk .bf16) (scaled_words rest word)

#axiomsClean weightCellCandidate2

end
end VeriTile.Triton.FP.MLPBackwardDX

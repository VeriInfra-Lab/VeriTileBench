import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution03
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution14

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem sameStage13 (rest : Algebra Carrier) (rows : Nat) (left right : State Carrier)
    (read0 : ∀ (i : Fin rows), left.mem "vmm_4" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)))=right.mem "candidate_vmm_3" (((((i.val / 2048) % 6144) * 2048) + (i.val % 2048))))
    (i : Fin (rows)) :
    (execOriginal13 rest rows left).val.mem "out" i.val =
      (execCandidate17 rest rows right).val.mem "out" i.val := by
  simp only [execOriginal13,execCandidate17]
  rw [PointwiseScratch.dense_at rows "out" _ _ i.val i.isLt, PointwiseScratch.dense_at rows "out" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,read0]

#axiomsClean sameStage13

end
end VeriTile.Triton.FP.MLPBackwardFC1

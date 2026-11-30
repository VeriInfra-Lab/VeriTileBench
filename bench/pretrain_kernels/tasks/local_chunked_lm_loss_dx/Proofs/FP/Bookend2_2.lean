import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate2

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem before2_2 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (cap : i<320) (oldBound : i<rows) (newBound : i<cols)
    (input : Corresponds s t "vgt" "candidate_vgt" 0 320) :
    (runOriginal2 rest rows s).val.mem "vto_copy" i = (runCandidate2 rest cols t).val.mem "candidate_vto_copy" i := by
  simp only [runOriginal2,runCandidate2]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ oldBound,
    PointwiseScratch.dense_at cols "candidate_vto_copy" _ _ _ newBound]
  try dsimp only
  have safe : i < 320 := by
    skip
    omega
  have same := input i safe
  simp only [Nat.zero_add] at same
  simp only [same]

#axiomsClean before2_2
end
end VeriTile.Triton.FP.ChunkedLM.DX

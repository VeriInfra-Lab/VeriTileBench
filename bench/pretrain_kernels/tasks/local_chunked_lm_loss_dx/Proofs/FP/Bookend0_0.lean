import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original0
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate0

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

theorem before0_0 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (cap : i<65536) (oldBound : i<rows) (newBound : i<cols)
    (input : Corresponds s t "parameter0" "parameter0" 0 65536) :
    (runOriginal0 rest rows s).val.mem "vmul" i = (runCandidate0 rest cols t).val.mem "candidate_vmul" i := by
  simp only [runOriginal0,runCandidate0]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ oldBound,
    PointwiseScratch.dense_at cols "candidate_vmul" _ _ _ newBound]
  try dsimp only
  have safe : (i /64 % 1024 *64 + i%64) < 65536 := by
    have row := Nat.mod_lt (i/64) (show 0 < 1024 by decide)
    omega
  have same := input (i /64 % 1024 *64 + i%64) safe
  simp only [Nat.zero_add] at same
  simp only [same]

#axiomsClean before0_0
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original33
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate160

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

theorem before33_160 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (cap : i<20480) (oldBound : i<rows) (newBound : i<cols)
    (input : BF16Corresponds s t "vmm_1" "candidate_vslice_scatter_3" 20480) :
    (runOriginal33 rest rows s).val.mem "out" i = (runCandidate160 rest cols t).val.mem "out" i := by
  simp only [runOriginal33,runCandidate160]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ oldBound,
    PointwiseScratch.dense_at cols "out" _ _ _ newBound]
  try dsimp only
  have safe : (i /64 % 320 *64 + i%64) < 20480 := by
    have row := Nat.mod_lt (i/64) (show 0 < 320 by decide)
    omega
  have same := input (i /64 % 320 *64 + i%64) safe
  rw [←same,bf16Cell,Cell.read_same]

#axiomsClean before33_160
end
end VeriTile.Triton.FP.ChunkedLM.DX

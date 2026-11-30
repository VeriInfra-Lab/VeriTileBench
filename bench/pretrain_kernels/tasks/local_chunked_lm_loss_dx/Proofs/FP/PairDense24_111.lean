import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original24
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate111

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pair24_111 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<96) (inside : (192+i)<rows) (localBound : i<cols)
    (mem0 : Corresponds s t "vscatter_add" "candidate_vscatter_add_2" 192 96)
    (mem1 : Corresponds s t "vgather_1" "candidate_vgather_11" 192 96) :
    (runOriginal24 rest rows s).val.mem "vadd_1" (192+i) =
      (runCandidate111 rest cols t).val.mem "candidate_vadd_17" i := by
  simp only [runOriginal24,runCandidate111]
  rw [PointwiseScratch.dense_at rows "vadd_1" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vadd_17" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,
    integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have outPart : (192+i)%320=(192+i) := Nat.mod_eq_of_lt (by omega)
  have inPart : i%96=i := Nat.mod_eq_of_lt (by omega)
  have lane0 : i < 96 := by omega
  have read0 := mem0 (i) lane0
  have lane1 : i < 96 := by omega
  have read1 := mem1 (i) lane1
  simp only [outPart,inPart,Nat.add_zero, read0, read1,Nat.zero_add]
  try rfl

#axiomsClean pair24_111
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original28
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate115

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

theorem pair28_115 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<96) (inside : (192+i)<rows) (localBound : i<cols)
    (mem0 : Corresponds s t "vgather_2" "candidate_vgather_12" 192 96)
    (mem1 : Corresponds s t "vadd" "candidate_vadd_16" 192 96) :
    (runOriginal28 rest rows s).val.mem "vadd_3" (192+i) =
      (runCandidate115 rest cols t).val.mem "candidate_vadd_19" i := by
  simp only [runOriginal28,runCandidate115]
  rw [PointwiseScratch.dense_at rows "vadd_3" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vadd_19" _ _ _ localBound]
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

#axiomsClean pair28_115
end
end VeriTile.Triton.FP.ChunkedLM.DX

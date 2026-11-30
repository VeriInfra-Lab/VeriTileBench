import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original11
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate137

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

theorem pair11_137 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<32) (inside : (288+i)<rows) (localBound : i<cols)
    (mem0 : Corresponds s t "vto_copy_2" "candidate_vmul_22" 0 1)
    (mem1 : Corresponds s t "vto_copy" "candidate_vto_copy" 0 320) :
    (runOriginal11 rest rows s).val.mem "vmul_2" (288+i) =
      (runCandidate137 rest cols t).val.mem "candidate_vmul_23" i := by
  simp only [runOriginal11,runCandidate137]
  rw [PointwiseScratch.dense_at rows "vmul_2" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vmul_23" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,
    integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have outPart : (288+i)%320=(288+i) := Nat.mod_eq_of_lt (by omega)
  have inPart : i%32=i := Nat.mod_eq_of_lt (by omega)
  have lane0 : 0 < 1 := by omega
  have read0 := mem0 (0) lane0
  simp only [Nat.zero_add] at read0
  have lane1 : (288+i) < 320 := by omega
  have read1 := mem1 ((288+i)) lane1
  simp only [Nat.zero_add] at read1
  simp only [outPart,inPart,Nat.add_zero,Nat.add_comm i 288, read0, read1,Nat.zero_add]
  try rfl

#axiomsClean pair11_137
end
end VeriTile.Triton.FP.ChunkedLM.DX

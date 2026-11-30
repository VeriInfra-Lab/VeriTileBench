import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original14
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate140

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

theorem pair14_140 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<32768) (inside : (294912+i)<rows) (localBound : i<cols)
    (mem0 : Corresponds s t "vto_copy_1" "candidate_vto_copy_18" 294912 32768)
    (mem1 : Corresponds s t "vmax_1_value" "candidate_vmax_8_value" 288 32) :
    (runOriginal14 rest rows s).val.mem "vsub_3" (294912+i) =
      (runCandidate140 rest cols t).val.mem "candidate_vsub_27" i := by
  simp only [runOriginal14,runCandidate140]
  rw [PointwiseScratch.dense_at rows "vsub_3" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vsub_27" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,
    integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have group : (294912+i)/1024=288+i/1024 := by omega
  have lane : (294912+i)%1024=i%1024 := by omega
  have outPart : (288+i/1024)%320=288+i/1024 := Nat.mod_eq_of_lt (by omega)
  have inPart : (i/1024)%32=i/1024 := Nat.mod_eq_of_lt (by omega)
  have oldFlat : (288+i/1024)*1024+i%1024=(294912+i) := by omega
  have newFlat : (i/1024)*1024+i%1024=i := by omega
  have lane0 : i < 32768 := by omega
  have read0 := mem0 (i) lane0
  have lane1 : i/1024 < 32 := by omega
  have read1 := mem1 (i/1024) lane1
  simp only [group,lane,outPart,inPart,oldFlat,newFlat, read0, read1,Nat.zero_add]
  try rfl

#axiomsClean pair14_140
end
end VeriTile.Triton.FP.ChunkedLM.DX

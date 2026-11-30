import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original7
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate47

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

theorem pair7_47 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<98304) (inside : (98304+i)<rows) (localBound : i<cols)
    (mem0 : Corresponds s t "vto_copy_1" "candidate_vto_copy_10" 98304 98304)
    (mem1 : Corresponds s t "vmax_1_value" "candidate_vmax_6_value" 96 96) :
    (runOriginal7 rest rows s).val.mem "vsub" (98304+i) =
      (runCandidate47 rest cols t).val.mem "candidate_vsub_16" i := by
  simp only [runOriginal7,runCandidate47]
  rw [PointwiseScratch.dense_at rows "vsub" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vsub_16" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,
    integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have group : (98304+i)/1024=96+i/1024 := by omega
  have lane : (98304+i)%1024=i%1024 := by omega
  have outPart : (96+i/1024)%320=96+i/1024 := Nat.mod_eq_of_lt (by omega)
  have inPart : (i/1024)%96=i/1024 := Nat.mod_eq_of_lt (by omega)
  have oldFlat : (96+i/1024)*1024+i%1024=(98304+i) := by omega
  have newFlat : (i/1024)*1024+i%1024=i := by omega
  have lane0 : i < 98304 := by omega
  have read0 := mem0 (i) lane0
  have lane1 : i/1024 < 96 := by omega
  have read1 := mem1 (i/1024) lane1
  simp only [group,lane,outPart,inPart,oldFlat,newFlat, read0, read1,Nat.zero_add]
  try rfl

#axiomsClean pair7_47
end
end VeriTile.Triton.FP.ChunkedLM.DX

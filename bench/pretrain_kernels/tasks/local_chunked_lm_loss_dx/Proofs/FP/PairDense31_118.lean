import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original31
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate118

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

theorem pair31_118 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<98304) (inside : (196608+i)<rows) (localBound : i<cols)
    (mem0 : Corresponds s t "vscatter_1" "candidate_vscatter_5" 196608 98304) :
    (runOriginal31 rest rows s).val.mem "vto_copy_3" (196608+i) =
      (runCandidate118 rest cols t).val.mem "candidate_vto_copy_15" i := by
  simp only [runOriginal31,runCandidate118]
  rw [PointwiseScratch.dense_at rows "vto_copy_3" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vto_copy_15" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralMod,
    integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have group : (196608+i)/1024=192+i/1024 := by omega
  have lane : (196608+i)%1024=i%1024 := by omega
  have outPart : (192+i/1024)%320=192+i/1024 := Nat.mod_eq_of_lt (by omega)
  have inPart : (i/1024)%96=i/1024 := Nat.mod_eq_of_lt (by omega)
  have oldFlat : (192+i/1024)*1024+i%1024=(196608+i) := by omega
  have newFlat : (i/1024)*1024+i%1024=i := by omega
  have lane0 : i < 98304 := by omega
  have read0 := mem0 (i) lane0
  simp only [group,lane,outPart,inPart,oldFlat,newFlat, read0,Nat.zero_add]
  try rfl

#axiomsClean pair31_118
end
end VeriTile.Triton.FP.ChunkedLM.DX

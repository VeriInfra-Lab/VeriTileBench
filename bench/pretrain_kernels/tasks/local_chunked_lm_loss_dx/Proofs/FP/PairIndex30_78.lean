import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.GatherIndex
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original30
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate78

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pair30_78 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i < 98304) (inside : 98304+i < rows) (localBound : i<cols)
    (dataEq : Corresponds s t "vadd_4" "candidate_vadd_14" 98304 (96*1024))
    (laneEq : Corresponds s t "vmax_1_index" "candidate_vmax_6_index" 96 96)
    (pickEq : Corresponds s t "vadd_3" "candidate_vadd_13" 96 96) :
    (runOriginal30 rest rows s).val.mem "vscatter_1" (98304+i) =
      (runCandidate78 rest cols t).val.mem "candidate_vscatter_3" i := by
  simp only [runOriginal30,runCandidate78]
  rw [PointwiseScratch.dense_at rows "vscatter_1" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vscatter_3" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have group : (98304+i)/1024=96+i/1024 := by omega
  have residue : (98304+i)%1024=i%1024 := by omega
  have signedResidue : ((98304+i : Nat) : Int)%1024=(i:Int)%1024 := by omega
  have unfolded : (96+i/1024)%320=96+i/1024 := Nat.mod_eq_of_lt (by omega)
  have confined : (i/1024)%96=i/1024 := Nat.mod_eq_of_lt (by omega)
  have fullLeft : (96+i/1024)*1024+i%1024=98304+i := by omega
  have fullRight : i/1024*1024+i%1024=i := by omega
  have a := dataEq i chunk
  have k := laneEq (i/1024) (by omega)
  have v := pickEq (i/1024) (by omega)


  simp only [group,residue,signedResidue,Nat.add_zero,unfolded,confined,fullLeft,fullRight,a,k,v]
  try rfl

#axiomsClean pair30_78
end
end VeriTile.Triton.FP.ChunkedLM.DX

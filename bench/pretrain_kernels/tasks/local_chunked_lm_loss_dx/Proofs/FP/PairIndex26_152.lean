import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.GatherIndex
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original26
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate152

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pair26_152 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i < 32768) (inside : 294912+i < rows) (localBound : i<cols)
    (dataEq : Corresponds s t "vadd_2" "candidate_vadd_24" 294912 (32*1024))
    (laneEq : Corresponds s t "parameter1" "parameter1" 0 320)
    (pickEq : Corresponds s t "vadd_1" "candidate_vadd_23" 288 32) :
    (runOriginal26 rest rows s).val.mem "vscatter" (294912+i) =
      (runCandidate152 rest cols t).val.mem "candidate_vscatter_6" i := by
  simp only [runOriginal26,runCandidate152]
  rw [PointwiseScratch.dense_at rows "vscatter" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vscatter_6" _ _ _ localBound]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have group : (294912+i)/1024=288+i/1024 := by omega
  have residue : (294912+i)%1024=i%1024 := by omega
  have signedResidue : ((294912+i : Nat) : Int)%1024=(i:Int)%1024 := by omega
  have unfolded : (288+i/1024)%320=288+i/1024 := Nat.mod_eq_of_lt (by omega)
  have confined : (i/1024)%32=i/1024 := Nat.mod_eq_of_lt (by omega)
  have fullLeft : (288+i/1024)*1024+i%1024=294912+i := by omega
  have fullRight : i/1024*1024+i%1024=i := by omega
  have a := dataEq i chunk
  have k := laneEq (288+i/1024) (by omega)
  have v := pickEq (i/1024) (by omega)
  simp only [Nat.zero_add] at k

  simp only [group,residue,signedResidue,Nat.add_zero,unfolded,confined,fullLeft,fullRight,a,k,v,Nat.add_comm (i/1024) 288]
  try rfl

#axiomsClean pair26_152
end
end VeriTile.Triton.FP.ChunkedLM.DX

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original19
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate145

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph (best)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pair19_145 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<32) (inside : 288+i<rows) (localBound : i<cols)
    (mem : Corresponds s t "vneg_3" "candidate_vneg_22" (288*1024) (32*1024)) :
    (runOriginal19 rest rows s).val.mem "vsum_4" (288+i) =
      (runCandidate145 rest cols t).val.mem "candidate_vsum_21" i := by
  simp only [runOriginal19,runCandidate145]
  rw [PointwiseScratch.dense_at rows "vsum_4" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vsum_21" _ _ _ localBound]
  let g : Fin rows := ⟨288+i,inside⟩
  let l : Fin cols := ⟨i,localBound⟩
  let lhs : Values Word .real [rows,1024] :=
    fun k => (s.mem "vneg_3" (k.1.val*1024+k.2.1.val)).read .real
  let rhs : Values Word .real [cols,1024] :=
    fun k => (t.mem "candidate_vneg_22" (k.1.val*1024+k.2.1.val)).read .real
  have values (k : Fin 1024) : lhs (g,k,PUnit.unit)=rhs (l,k,PUnit.unit) := by
    have laneBound := k.isLt
    unfold lhs rhs g l
    dsimp only [Fin.val_mk]
    try rw [Nat.mod_eq_of_lt laneBound]
    have shifted : (288+i)*1024+k.val=288*1024+(i*1024+k.val) := by omega
    rw [shifted, mem (i*1024+k.val) (by omega)]
  change Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).reduceSum (some .fp32) 1 Bool.false lhs (g,PUnit.unit))) =
    Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).reduceSum (some .fp32) 1 Bool.false rhs (l,PUnit.unit)))
  rw [rowSum rest lhs rhs g l values]

#axiomsClean pair19_145
end
end VeriTile.Triton.FP.ChunkedLM.DX

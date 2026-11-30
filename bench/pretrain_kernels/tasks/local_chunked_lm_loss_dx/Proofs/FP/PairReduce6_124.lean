import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Original6
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate124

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

theorem pair6_124 (rest : Algebra Word) (rows cols : Nat) (s t : State Word)
    (i : Nat) (chunk : i<32) (inside : 288+i<rows) (localBound : i<cols)
    (mem : Corresponds s t "vto_copy_1" "candidate_vto_copy_18" (288*1024) (32*1024)) :
    (runOriginal6 rest rows s).val.mem "vmax_1_index" (288+i) =
      (runCandidate124 rest cols t).val.mem "candidate_vmax_8_index" i := by
  simp only [runOriginal6,runCandidate124]
  rw [PointwiseScratch.dense_at rows "vmax_1_index" _ _ _ inside,
    PointwiseScratch.dense_at cols "candidate_vmax_8_index" _ _ _ localBound]
  let g : Fin rows := ⟨288+i,inside⟩
  let l : Fin cols := ⟨i,localBound⟩
  let lhs : Values Word .real [rows,1024] :=
    fun k => (s.mem "vto_copy_1" (k.1.val*1024+k.2.1.val%1024)).read .real
  let rhs : Values Word .real [cols,1024] :=
    fun k => (t.mem "candidate_vto_copy_18" (k.1.val*1024+k.2.1.val%1024)).read .real
  have values (k : Fin 1024) : lhs (g,k,PUnit.unit)=rhs (l,k,PUnit.unit) := by
    have laneBound := k.isLt
    unfold lhs rhs g l
    dsimp only [Fin.val_mk]
    try rw [Nat.mod_eq_of_lt laneBound]
    have shifted : (288+i)*1024+k.val=288*1024+(i*1024+k.val) := by omega
    rw [shifted, mem (i*1024+k.val) (by omega)]
  change signed (Int.ofNat (best (by decide : 0<1024)
       (fun k => (lhs (g,k,PUnit.unit)).f32)).val) =
    signed (Int.ofNat (best (by decide : 0<1024)
       (fun k => (rhs (l,k,PUnit.unit)).f32)).val)
  rw [rowArgmax (by decide : 0<1024) _ _ (fun k => congrArg (fun v : Word => v.f32) (values k))]

#axiomsClean pair6_124
end
end VeriTile.Triton.FP.ChunkedLM.DX

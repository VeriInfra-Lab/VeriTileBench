import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Labels
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.OriginalExec
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.CandidateExec

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 13500
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def gatherAddress (row : Nat) (cls : Int) : Nat :=
  let r : Int := row
  let removed := if cls<0 then -(1024*(-cls/1024)) else 1024*(cls/1024)
  (r/2%128*2048 + r%2*1024 + (cls-removed)).toNat

theorem gather_address (row : Fin 256) (cls : Int) (lo : 0≤cls) (hi : cls<1024) :
    gatherAddress row.val cls=row.val*1024+cls.toNat := by
  unfold gatherAddress
  dsimp only
  have zeroDiv : cls/1024=0 := by omega
  rw [if_neg (not_lt_of_ge lo),zeroDiv]
  have rowBound := row.isLt
  omega

theorem gather_bound (row : Fin 256) (cls : Int) (lo : 0≤cls) (hi : cls<1024) :
    gatherAddress row.val cls<262144 := by
  rw [gather_address row cls lo hi]
  have rowBound := row.isLt
  omega

theorem gather_original (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) :
    (originalStage10Exec rest 256 s).val.mem "vgather" i.val =
      Cell.mk .real ((s.mem "vto_copy" (gatherAddress i.val
        ((s.mem "vwhere_1" i.val).read .int))).read .real) := by
  simp only [originalStage10Exec]
  rw [dense_at 256 "vgather" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,IntegerExpr.sameShape,
    Int.add_zero,Int.zero_add,rowIndex,path,ofFloat,toFloat]
  rfl

theorem gather_candidate (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) :
    (candidateStage10Exec rest 256 s).val.mem "candidate_vgather" i.val =
      Cell.mk .real ((s.mem "candidate_vto_copy" (gatherAddress i.val
        ((s.mem "candidate_vclamp_min" i.val).read .int))).read .real) := by
  simp only [candidateStage10Exec]
  rw [dense_at 256 "candidate_vgather" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,IntegerExpr.sameShape,
    Int.add_zero,Int.zero_add,rowIndex,path,ofFloat,toFloat]
  rfl

theorem agree_gather (rest : Algebra Carrier) (a b : State Carrier)
    (values : ∀ v : Fin 262144, a.mem "vto_copy" v.val=b.mem "candidate_vto_copy" v.val)
    (labels : ∀ i : Fin 256, a.mem "vwhere_1" i.val=b.mem "candidate_vclamp_min" i.val)
    (admitted : ∀ i : Fin 256, 0≤(a.mem "vwhere_1" i.val).read .int ∧
      (a.mem "vwhere_1" i.val).read .int<1024) (i : Fin 256) :
    (originalStage10Exec rest 256 a).val.mem "vgather" i.val =
      (candidateStage10Exec rest 256 b).val.mem "candidate_vgather" i.val := by
  rw [gather_original,gather_candidate,←labels i]
  have valid := gather_bound i _ (admitted i).1 (admitted i).2
  rw [values ⟨_,valid⟩]

#axiomsClean gather_bound
#axiomsClean agree_gather
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore

import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.OriginalExec

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 13500
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem row_index (j : Fin 256) : j.val/2%128*2+j.val%2=j.val := by
  have h := j.isLt
  omega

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

theorem gather_original_22 (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) :
    (originalStage22Exec rest 256 s).val.mem "vgather_1" i.val =
      Cell.mk .real ((s.mem "vneg_4" (gatherAddress i.val
        ((s.mem "vwhere_1" i.val).read .int))).read .real) := by
  simp only [originalStage22Exec]
  rw [dense_at 256 "vgather_1" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,IntegerExpr.sameShape,
    Int.add_zero,Int.zero_add,path,ofFloat,toFloat]
  rfl

theorem verify_original_22 (rest : Algebra Carrier) (s : State Carrier)
    (contents : ∀ j : Fin 262144, s.mem "vneg_4" j.val=negativeZeroCell)
    (labels : ∀ j : Fin 256, s.mem "vwhere_1" j.val=labelCell) (j : Fin 256) :
    (originalStage22Exec rest 256 s).val.mem "vgather_1" j.val=negativeZeroCell := by
  rw [gather_original_22,labels j]
  have bound : gatherAddress j.val (0:Int)<262144 := gather_bound j 0 (by decide) (by decide)
  change Cell.mk .real ((s.mem "vneg_4" (gatherAddress j.val 0)).read .real)=negativeZeroCell
  rw [contents ⟨_,bound⟩]
  rfl

theorem gather_original_26 (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) :
    (originalStage26Exec rest 256 s).val.mem "vgather_2" i.val =
      Cell.mk .real ((s.mem "vscatter" (gatherAddress i.val
        ((s.mem "vmax_1_index" i.val).read .int))).read .real) := by
  simp only [originalStage26Exec]
  rw [dense_at 256 "vgather_2" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,IntegerExpr.sameShape,
    Int.add_zero,Int.zero_add,path,ofFloat,toFloat]
  rfl

theorem verify_original_26 (rest : Algebra Carrier) (s : State Carrier)
    (contents : ∀ j : Fin 262144, s.mem "vscatter" j.val=zeroCell)
    (labels : ∀ j : Fin 256, s.mem "vmax_1_index" j.val=labelCell) (j : Fin 256) :
    (originalStage26Exec rest 256 s).val.mem "vgather_2" j.val=zeroCell := by
  rw [gather_original_26,labels j]
  have bound : gatherAddress j.val (0:Int)<262144 := gather_bound j 0 (by decide) (by decide)
  change Cell.mk .real ((s.mem "vscatter" (gatherAddress j.val 0)).read .real)=zeroCell
  rw [contents ⟨_,bound⟩]
  rfl

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX

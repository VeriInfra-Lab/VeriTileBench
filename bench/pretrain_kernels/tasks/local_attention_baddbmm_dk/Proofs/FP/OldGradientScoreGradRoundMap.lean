import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NumericalModel
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


theorem oldGradientScoreGradRound_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 262144) % 2) * 262144) + (((j.val / 16384) % 16) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 524288 := by
  omega

def oldGradientScoreGradRoundRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (oldGradientScoreGradRoundWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldGradientScoreGradRoundWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem oldGradientScoreGradRound_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vto_copy_3") (read0 : 524288≤b "vsoftmax_backward_data") :
    Safety.traceSafeList (profile mla rest) b (oldGradientScoreGradRoundWidth n).surfaceBody s := by
  simp [oldGradientScoreGradRoundWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (oldGradientScoreGradRound_bound_0 n j).trans_le read0)

theorem oldGradientScoreGradRound_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldGradientScoreGradRoundRun n mla rest s).val.mem "vto_copy_3" j.val=Cell.mk .bf16 ((profile mla rest).cast none .real .bf16 ((s.mem "vsoftmax_backward_data" ((((j.val / 262144) % 2) * 262144) + (((j.val / 16384) % 16) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real)) := by
  simp only [oldGradientScoreGradRoundRun]
  rw [dense_at n "vto_copy_3" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem oldGradientScoreGradRound_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vto_copy_3") (n ≤ i)) :
    (oldGradientScoreGradRoundRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [oldGradientScoreGradRoundRun]
  exact dense_frame n "vto_copy_3" _ _ r i outside

#axiomsClean oldGradientScoreGradRound_safe
#axiomsClean oldGradientScoreGradRound_cell

end
end VeriTile.Triton.FP.BaddbmmMask

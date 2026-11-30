import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.MlaQuerySource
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


theorem oldMlaQueryReturn_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192)) < 196608 := by
  omega

def oldMlaQueryReturnRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (oldMlaQueryReturnWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaQueryReturnWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem oldMlaQueryReturn_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "out") (read0 : 196608≤b "vbmm_3") :
    Safety.traceSafeList (profile mla rest) b (oldMlaQueryReturnWidth n).surfaceBody s := by
  simp [oldMlaQueryReturnWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (oldMlaQueryReturn_bound_0 n j).trans_le read0)

theorem oldMlaQueryReturn_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldMlaQueryReturnRun n mla rest s).val.mem "out" j.val=Cell.mk .bf16 (((s.mem "vbmm_3" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16)) := by
  simp only [oldMlaQueryReturnRun]
  rw [dense_at n "out" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem oldMlaQueryReturn_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "out") (n ≤ i)) :
    (oldMlaQueryReturnRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [oldMlaQueryReturnRun]
  exact dense_frame n "out" _ _ r i outside

#axiomsClean oldMlaQueryReturn_safe
#axiomsClean oldMlaQueryReturn_cell

end
end VeriTile.Triton.FP.BaddbmmMask

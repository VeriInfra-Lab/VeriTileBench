import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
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


theorem oldMlaForwardAdd_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

theorem oldMlaForwardAdd_bound_1 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 32768 := by
  omega

def oldMlaForwardAddRun (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M (oldMlaForwardAddWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardAddWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem oldMlaForwardAdd_safe (n : Nat) (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vadd") (read0 : 131072≤b "vmul") (read1 : 32768≤b "vmasked_fill") :
    Safety.traceSafeList M b (oldMlaForwardAddWidth n).surfaceBody s := by
  simp [oldMlaForwardAddWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    exact (oldMlaForwardAdd_bound_0 n j).trans_le read0
  · intro j
    exact (oldMlaForwardAdd_bound_1 n j).trans_le read1
  · intro j
    exact j.isLt.trans_le output

theorem oldMlaForwardAdd_cell (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldMlaForwardAddRun n M s).val.mem "vadd" j.val=Cell.mk .bf16 (M.cast none .bf16 .bf16 (M.binary none .bf16 .add ((s.mem "vmul" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((s.mem "vmasked_fill" ((((j.val / 65536) % 2) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16))) := by
  simp only [oldMlaForwardAddRun]
  rw [dense_at n "vadd" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem oldMlaForwardAdd_frame (n : Nat) (M : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vadd") (n ≤ i)) :
    (oldMlaForwardAddRun n M s).val.mem r i=s.mem r i := by
  simp only [oldMlaForwardAddRun]
  exact dense_frame n "vadd" _ _ r i outside

#axiomsClean oldMlaForwardAdd_safe
#axiomsClean oldMlaForwardAdd_cell

end
end VeriTile.Triton.FP.BaddbmmMask

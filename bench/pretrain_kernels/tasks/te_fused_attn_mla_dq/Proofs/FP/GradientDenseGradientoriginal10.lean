import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientGradientWidths
import bench.support.FP.PointwiseScratch
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices

theorem gradientOriginal10_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def gradientOriginal10Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (gradientOriginal10Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [gradientOriginal10Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem gradientOriginal10_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vto_copy_3") (read0 : 131072≤b "vsoftmax_backward_data") :
    Safety.traceSafeList (selected rest) b (gradientOriginal10Width n).surfaceBody s := by
  simp [gradientOriginal10Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (gradientOriginal10_bound_0 n j).trans_le read0)

theorem gradientOriginal10_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (gradientOriginal10Run n rest s).val.mem "vto_copy_3" j.val=Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s.mem "vsoftmax_backward_data" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real)) := by
  simp only [gradientOriginal10Run]
  rw [dense_at n "vto_copy_3" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem gradientOriginal10_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vto_copy_3") (n ≤ i)) :
    (gradientOriginal10Run n rest s).val.mem r i=s.mem r i := by
  simp only [gradientOriginal10Run]
  exact dense_frame n "vto_copy_3" _ _ r i outside

#axiomsClean gradientOriginal10_safe
#axiomsClean gradientOriginal10_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward

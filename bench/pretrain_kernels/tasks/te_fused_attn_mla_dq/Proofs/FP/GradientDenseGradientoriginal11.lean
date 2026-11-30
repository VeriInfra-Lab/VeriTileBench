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

theorem gradientOriginal11_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def gradientOriginal11Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (gradientOriginal11Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [gradientOriginal11Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem gradientOriginal11_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vmul_1") (read0 : 131072≤b "vto_copy_3") :
    Safety.traceSafeList (selected rest) b (gradientOriginal11Width n).surfaceBody s := by
  simp [gradientOriginal11Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (gradientOriginal11_bound_0 n j).trans_le read0)

theorem gradientOriginal11_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (gradientOriginal11Run n rest s).val.mem "vmul_1" j.val=Cell.mk .bf16 ((selected rest).cast none .bf16 .bf16 ((selected rest).binary none .bf16 .mul ((s.mem "vto_copy_3" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((selected rest).cast none .real .bf16 ((selected rest).literal none .real 0.07216878364870323)))) := by
  simp only [gradientOriginal11Run]
  rw [dense_at n "vmul_1" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem gradientOriginal11_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vmul_1") (n ≤ i)) :
    (gradientOriginal11Run n rest s).val.mem r i=s.mem r i := by
  simp only [gradientOriginal11Run]
  exact dense_frame n "vmul_1" _ _ r i outside

#axiomsClean gradientOriginal11_safe
#axiomsClean gradientOriginal11_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward

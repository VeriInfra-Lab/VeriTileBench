import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Widths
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

theorem original4_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

theorem original4_bound_1 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 32768 := by
  omega

def original4Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (original4Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original4Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem original4_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vadd") (read0 : 131072≤b "vmul") (read1 : 32768≤b "vmasked_fill") :
    Safety.traceSafeList (selected rest) b (original4Width n).surfaceBody s := by
  simp [original4Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  · intro j
    change ((((j.1 / 65536) % 2) * 65536) + (((j.1 / 16384) % 4) * 16384) +
      (((j.1 / 128) % 128) * 128) + (j.1 % 128)) < b "vmul"
    exact (original4_bound_0 n j).trans_le read0
  · intro j
    change ((((j.1 / 65536) % 2) * 16384) + (((j.1 / 128) % 128) * 128) +
      (j.1 % 128)) < b "vmasked_fill"
    exact (original4_bound_1 n j).trans_le read1
  · intro j
    exact j.isLt.trans_le output


theorem original4_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (original4Run n rest s).val.mem "vadd" j.val=Cell.mk .bf16 ((selected rest).cast none .bf16 .bf16 ((selected rest).binary none .bf16 .add ((s.mem "vmul" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((s.mem "vmasked_fill" ((((j.val / 65536) % 2) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16))) := by
  simp only [original4Run]
  rw [dense_at n "vadd" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem original4_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vadd") (n ≤ i)) :
    (original4Run n rest s).val.mem r i=s.mem r i := by
  simp only [original4Run]
  exact dense_frame n "vadd" _ _ r i outside

#axiomsClean original4_safe
#axiomsClean original4_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward

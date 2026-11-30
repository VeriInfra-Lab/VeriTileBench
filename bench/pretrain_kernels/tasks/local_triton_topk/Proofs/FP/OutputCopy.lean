import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.OutputSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchBase

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem copy_index_bound (w : Nat) (positive : 0<w) (j : Nat) : readIndex w 256 j j < 256*w := by
  have row := Nat.mod_lt (j/w) (by decide : 0 < 256)
  have lane := Nat.mod_lt j positive
  calc
    readIndex w 256 j j < ((j/w)%256)*w+w := Nat.add_lt_add_left lane _
    _ = (((j/w)%256)+1)*w := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ 256*w := Nat.mul_le_mul_right _ (by omega)

def copyRun {α : Type} [Inhabited α] (M : Algebra α) (r : RegionName) (w : Nat) (s : State α) :
    {t : State α // run M (outputCopy r w).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [outputCopy,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl

theorem copy_safe {α : Type} [Inhabited α] (M : Algebra α) (r : RegionName)
    (w : Nat) (positive : 0<w) (s : State α) (b : RegionName→Nat)
    (source : 256*w≤b r) (out : 256*w≤b "out") :
    Safety.traceSafeList M b (outputCopy r w).surfaceBody s := by
  simp [outputCopy,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  constructor
  · intro j
    exact (copy_index_bound w positive j.val).trans_le source
  · intro j
    exact j.isLt.trans_le out

theorem copy_frame {α : Type} [Inhabited α] (M : Algebra α) (r : RegionName)
    (w : Nat) (s : State α) (q : RegionName) (i : Nat) (outside : Or (q ≠ "out") (256*w ≤ i)) :
    (copyRun M r w s).val.mem q i=s.mem q i := by
  simp only [copyRun]
  exact dense_frame (256*w) "out" _ _ q i outside

theorem copy_cell {α : Type} [Inhabited α] (M : Algebra α) (r : RegionName)
    (w : Nat) (s : State α) (j : Fin (256*w)) :
    (copyRun M r w s).val.mem "out" j.val=Cell.mk .bf16 ((s.mem r (readIndex w 256 j.val j.val)).read .bf16) := by
  simp only [copyRun]
  exact dense_at (256*w) "out" _ _ j.val j.isLt

theorem copy_agree {α : Type} [Inhabited α] (M : Algebra α) (r q : RegionName)
    (w : Nat) (positive : 0<w) (s t : State α) (same : Agree (256*w) s t r q) :
    Agree (256*w) (copyRun M r w s).val (copyRun M q w t).val "out" "out" := by
  intro j
  rw [copy_cell M r w s j,copy_cell M q w t j]
  exact congrArg (fun c : Cell α=>Cell.mk .bf16 (c.read .bf16))
    (same ⟨readIndex w 256 j.val j.val,copy_index_bound w positive j.val⟩)

#axiomsClean copy_safe
#axiomsClean copy_agree
end
end VeriTile.Triton.FP.StableTopKScratch

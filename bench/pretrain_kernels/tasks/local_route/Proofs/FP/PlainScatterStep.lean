import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScatterCore
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScatterSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6900000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

structure PlainScatterReady {α : Type} (n : Nat) (s : State α) (acc : ScatterValues α n) : Prop where
  lanes : s.regs .nat [n] "r11_z"=some (fun i=>i.1.val)
  accum : s.regs .real [n] "r11_value"=some acc

def plainScatterSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (plainScatterHead n d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [plainScatterHead,plainScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem plainScatter_setup_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    PlainScatterReady n (plainScatterSetup n M d s).val (fun _=>scatterZero M) := by
  constructor <;> simp [plainScatterSetup,State.setReg,scatterZero,ofFloat,toFloat]

theorem plainScatter_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (bounds : RegionName→Nat) : Safety.traceSafeList M bounds (plainScatterHead n d) s := by
  simp [plainScatterHead,plainScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]

def plainScatterStep {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (cur : Nat) (ready : PlainScatterReady n s acc) :
    {t : State α // run M (plainScatterLoop n d) (s.setReg "r11_lane" .nat [] (fun _=>cur))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [plainScatterLoop,plainScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

theorem plainScatter_step_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : PlainScatterReady n s a) (indices : SortIndex) (g : Gradient α)
    (picked : ∀ i : Fin 32768, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 1536, (s.mem d.weighted i.val).read .real=g i) :
    PlainScatterReady n (plainScatterStep n M d s a cur ready).val (advanceScatter n indices g cur a) := by
  constructor
  · simp [plainScatterStep,State.setReg,ready.lanes,ready.accum]
  · simp [plainScatterStep,State.setReg,ready.lanes,ready.accum]
    funext i
    have x := picked ⟨readIndex 128 256 i.1.val cur,address_bound i.1.val cur⟩
    have y := grad ⟨gradientAddress i.1.val cur,gradient_bound i.1.val cur⟩
    simp only [readIndex,gradientAddress,Fin.val_mk] at x y
    simp [advanceScatter,readIndex,gradientAddress,integralMod,x,y,ofFloat,toFloat,bop,
      Broadcast.leftIndex,Broadcast.rightIndex]

theorem plainScatter_step_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : PlainScatterReady n s a) (bounds : RegionName→Nat)
    (rank : 32768≤bounds d.sortedIndex) (grad : 1536≤bounds d.weighted) :
    Safety.traceSafeList M bounds (plainScatterLoop n d) (s.setReg "r11_lane" .nat [] (fun _=>cur)) := by
  simp [plainScatterLoop,plainScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,ready.lanes,ready.accum]
  constructor
  · intro i
    exact (address_bound i.val cur).trans_le rank
  · intro i
    exact (gradient_bound i.val cur).trans_le grad

theorem plainScatter_step_memory {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : PlainScatterReady n s a) :
    (plainScatterStep n M d s a cur ready).val.mem=s.mem := rfl

#axiomsClean plainScatter_setup_ready
#axiomsClean plainScatter_step_ready
#axiomsClean plainScatter_step_safe
end
end VeriTile.Triton.FP.RouterScratch

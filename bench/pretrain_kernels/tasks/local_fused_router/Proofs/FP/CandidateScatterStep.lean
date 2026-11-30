import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScatterCore
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.ScatterSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6900000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

structure FusedScatterReady {α : Type} (n : Nat) (s : State α) (acc : ScatterValues α n) : Prop where
  lanes : s.regs .nat [n] "r8_z"=some (fun i=>i.1.val)
  accum : s.regs .real [n] "r8_value"=some acc

def fusedScatterSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (fusedScatterHead n d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedScatterHead,fusedScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem fusedScatter_setup_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    FusedScatterReady n (fusedScatterSetup n M d s).val (fun _=>scatterZero M) := by
  constructor <;> simp [fusedScatterSetup,State.setReg,scatterZero,ofFloat,toFloat]

theorem fusedScatter_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (bounds : RegionName→Nat) : Safety.traceSafeList M bounds (fusedScatterHead n d) s := by
  simp [fusedScatterHead,fusedScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]

def fusedScatterStep {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (cur : Nat) (ready : FusedScatterReady n s acc) :
    {t : State α // run M (fusedScatterLoop n d) (s.setReg "r8_lane" .nat [] (fun _=>cur))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedScatterLoop,fusedScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

theorem fusedScatter_step_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : FusedScatterReady n s a) (indices : SortIndex) (g : Gradient α)
    (picked : ∀ i : Fin 32768, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 1536, (s.mem d.weighted i.val).read .real=g i) :
    FusedScatterReady n (fusedScatterStep n M d s a cur ready).val (advanceScatter n indices g cur a) := by
  constructor
  · simp [fusedScatterStep,State.setReg,ready.lanes,ready.accum]
  · simp [fusedScatterStep,State.setReg,ready.lanes,ready.accum]
    funext i
    have x := picked ⟨readIndex 128 256 i.1.val cur,address_bound i.1.val cur⟩
    have y := grad ⟨gradientAddress i.1.val cur,gradient_bound i.1.val cur⟩
    simp only [readIndex,gradientAddress,Fin.val_mk] at x y
    simp [advanceScatter,readIndex,gradientAddress,integralMod,x,y,ofFloat,toFloat,bop,
      Broadcast.leftIndex,Broadcast.rightIndex]

theorem fusedScatter_step_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : FusedScatterReady n s a) (bounds : RegionName→Nat)
    (rank : 32768≤bounds d.sortedIndex) (grad : 1536≤bounds d.weighted) :
    Safety.traceSafeList M bounds (fusedScatterLoop n d) (s.setReg "r8_lane" .nat [] (fun _=>cur)) := by
  simp [fusedScatterLoop,fusedScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,ready.lanes,ready.accum]
  constructor
  · intro i
    exact (address_bound i.val cur).trans_le rank
  · intro i
    exact (gradient_bound i.val cur).trans_le grad

theorem fusedScatter_step_memory {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : FusedScatterReady n s a) :
    (fusedScatterStep n M d s a cur ready).val.mem=s.mem := rfl

#axiomsClean fusedScatter_setup_ready
#axiomsClean fusedScatter_step_ready
#axiomsClean fusedScatter_step_safe
end
end VeriTile.Triton.FP.RouterScratch

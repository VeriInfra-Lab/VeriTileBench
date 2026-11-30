import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.BackwardSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6900000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

abbrev Gradient α := Fin 2048 → α
abbrev SortIndex := Fin 1048576 → Int
abbrev ScatterValues α n := Values α .bf16 [n]

def gradientAddress (z step : Nat) : Nat :=
  ((z/4096)%256)*8+step%8

theorem gradient_bound (z step : Nat) : gradientAddress z step<2048 := by
  have hr := Nat.mod_lt (z/4096) (by decide : 0 < 256)
  have hc := Nat.mod_lt step (by decide : 0 < 8)
  unfold gradientAddress
  omega

def scatterZero {α : Type} (M : Algebra α) : α :=
  M.cast none .real .bf16 (M.literal none .real 0.0)

def advanceScatter {α : Type} (n : Nat) (M : Algebra α) (indices : SortIndex)
    (g : Gradient α) (cur : Nat) (acc : ScatterValues α n) : ScatterValues α n :=
  fun i=>
    let z := i.1.val
    let picked := indices ⟨readIndex 4096 256 z cur,address_bound z cur⟩
    let value := g ⟨gradientAddress z cur,gradient_bound z cur⟩
    if picked = Int.ofNat (z%4096) then M.binary none .bf16 .add (acc i) value else acc i

def computeScatter {α : Type} (n : Nat) (M : Algebra α) (indices : SortIndex)
    (g : Gradient α) (cur : Nat) : ScatterValues α n :=
  (List.range cur).foldl (fun acc step=>advanceScatter n M indices g step acc) (fun _=>scatterZero M)

theorem scatter_succ {α : Type} (n : Nat) (M : Algebra α) (indices : SortIndex)
    (g : Gradient α) (cur : Nat) :
    computeScatter n M indices g (cur+1)=advanceScatter n M indices g cur
      (computeScatter n M indices g cur) := by
  simp [computeScatter,List.range_succ,List.foldl_append]

structure ScatterReady {α : Type} (n : Nat) (s : State α) (acc : ScatterValues α n) : Prop where
  lanes : s.regs .nat [n] "r5_z"=some (fun i=>i.1.val)
  accum : s.regs .bf16 [n] "r5_value"=some acc

def scatterSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (scatterHead n d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterHead,backwardScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem scatter_setup_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    ScatterReady n (scatterSetup n M d s).val (fun _=>scatterZero M) := by
  constructor <;> simp [scatterSetup,State.setReg,scatterZero,ofFloat,toFloat]

theorem scatter_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (bounds : RegionName→Nat) : Safety.traceSafeList M bounds (scatterHead n d) s := by
  simp [scatterHead,backwardScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]

def scatterStep {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (cur : Nat) (ready : ScatterReady n s acc) :
    {t : State α // run M (scatterLoop n d) (s.setReg "r5_lane" .nat [] (fun _=>cur))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterLoop,backwardScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

theorem scatter_step_ready {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : ScatterReady n s a) (indices : SortIndex) (g : Gradient α)
    (picked : ∀ i : Fin 1048576, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 2048, (s.mem "input1" i.val).read .bf16=g i) :
    ScatterReady n (scatterStep n M d s a cur ready).val (advanceScatter n M indices g cur a) := by
  constructor
  · simp [scatterStep,State.setReg,ready.lanes,ready.accum]
  · simp [scatterStep,State.setReg,ready.lanes,ready.accum]
    funext i
    have x := picked ⟨readIndex 4096 256 i.1.val cur,address_bound i.1.val cur⟩
    have y := grad ⟨gradientAddress i.1.val cur,gradient_bound i.1.val cur⟩
    simp only [readIndex,gradientAddress,Fin.val_mk] at x y
    simp [advanceScatter,readIndex,gradientAddress,integralMod,x,y,ofFloat,toFloat,bop,
      Broadcast.leftIndex,Broadcast.rightIndex]

theorem scatter_step_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : ScatterReady n s a) (bounds : RegionName→Nat)
    (rank : 1048576≤bounds d.sortedIndex) (grad : 2048≤bounds "input1") :
    Safety.traceSafeList M bounds (scatterLoop n d) (s.setReg "r5_lane" .nat [] (fun _=>cur)) := by
  simp [scatterLoop,backwardScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,ready.lanes,ready.accum]
  constructor
  · intro i
    exact (address_bound i.val cur).trans_le rank
  · intro i
    exact (gradient_bound i.val cur).trans_le grad

theorem scatter_step_memory {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (a : ScatterValues α n) (cur : Nat) (ready : ScatterReady n s a) :
    (scatterStep n M d s a cur ready).val.mem=s.mem := rfl

#axiomsClean scatter_succ
#axiomsClean scatter_setup_ready
#axiomsClean scatter_step_ready
#axiomsClean scatter_step_safe
end
end VeriTile.Triton.FP.StableTopKScratch

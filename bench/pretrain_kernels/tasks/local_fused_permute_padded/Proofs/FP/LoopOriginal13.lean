import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedPermutePair (model)
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices List.finRange

structure LoopOriginal13Ready (s : State Word) (v : Values Word .int [32768]) : Prop where
  line : s.regs .nat [32768] "r13_z"=some (fun i=>i.1.val)
  value : s.regs .int [32768] "r13_value"=some v

def invLoopOriginal13 (s : State Word) : Prop := ∃ v, LoopOriginal13Ready s v

def startLoopOriginal13 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockOriginal130 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal130,stageOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoopOriginal13_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockOriginal130 s := by
  simp [blockOriginal130,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoopOriginal13_ready (rest : Algebra Word) (s : State Word) : invLoopOriginal13 (startLoopOriginal13 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoopOriginal13,State.setReg]

def stepLoopOriginal13 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : LoopOriginal13Ready s v) :
    {t : State Word // run (model rest) loopOriginal130
      (s.setReg "r13_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopOriginal130,stageOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoopOriginal13_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : LoopOriginal13Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "vto_copy_7") :
    Safety.traceSafeList (model rest) b loopOriginal130
      (s.setReg "r13_lane" .nat [] (fun _=>cursor)) := by
  simp [loopOriginal130,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor%256*128+i.val%128 < b "vto_copy_7"
  omega

theorem stepLoopOriginal13_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : LoopOriginal13Ready s v) :
    invLoopOriginal13 (stepLoopOriginal13 rest s cursor v ready).val := by
  let t := (stepLoopOriginal13 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [32768], t.regs .int [32768] "r13_value"=some next := by
    simp [t,stepLoopOriginal13,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoopOriginal13,State.setReg,ready.line]

def finishLoopOriginal13 (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : LoopOriginal13Ready s v) : {t : State Word // run (model rest) blockOriginal131 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal131,stageOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoopOriginal13_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : LoopOriginal13Ready s v) (b : RegionName→Nat) (output : 32768≤b "vcumsum_3") :
    Safety.traceSafeList (model rest) b blockOriginal131 s := by
  simp [blockOriginal131,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoopOriginal13_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : LoopOriginal13Ready s v) (r : RegionName) (i : Nat) (outside : r≠"vcumsum_3" ∨ 32768 ≤ i) :
    (finishLoopOriginal13 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoopOriginal13]
  exact DenseRoundtrip.dense_frame 32768 "vcumsum_3" _ _ r i outside

attribute [local irreducible] startLoopOriginal13 stepLoopOriginal13 finishLoopOriginal13 in
theorem executeLoopOriginal13 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "vto_copy_7") (output : 32768≤b "vcumsum_3") :
    ∃ out, Trace (model rest) b (stageOriginal13.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"vcumsum_3" ∨ 32768 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoopOriginal13 rest s
  have first : Trace (model rest) b blockOriginal130 s start.val :=
    ⟨start.property,startLoopOriginal13_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoopOriginal13 t) :
      ∃ u, Trace (model rest) b loopOriginal130 (t.setReg "r13_lane" .nat [] (fun _=>i)) u ∧
        invLoopOriginal13 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoopOriginal13 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoopOriginal13_safe rest t i value ready b inside input⟩,
      stepLoopOriginal13_ready rest t i value ready,by unfold u stepLoopOriginal13; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r13_lane" 256 loopOriginal130 invLoopOriginal13 step start.val (startLoopOriginal13_ready rest s)
  let last := finishLoopOriginal13 rest middle value ready
  have finish : Trace (model rest) b blockOriginal131 middle last.val :=
    ⟨last.property,finishLoopOriginal13_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesOriginal13]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoopOriginal13; rfl
    exact (finishLoopOriginal13_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoopOriginal13
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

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

structure LoopOriginal10Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r10_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r10_value"=some v

def invLoopOriginal10 (s : State Word) : Prop := ∃ v, LoopOriginal10Ready s v

def startLoopOriginal10 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockOriginal100 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal100,stageOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoopOriginal10_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockOriginal100 s := by
  simp [blockOriginal100,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoopOriginal10_ready (rest : Algebra Word) (s : State Word) : invLoopOriginal10 (startLoopOriginal10 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoopOriginal10,State.setReg]

def stepLoopOriginal10 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopOriginal10Ready s v) :
    {t : State Word // run (model rest) loopOriginal100
      (s.setReg "r10_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopOriginal100,stageOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoopOriginal10_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopOriginal10Ready s v) (b : RegionName→Nat)
    (inside : cursor<128) (input : 128≤b "vmul_1") :
    Safety.traceSafeList (model rest) b loopOriginal100
      (s.setReg "r10_lane" .nat [] (fun _=>cursor)) := by
  simp [loopOriginal100,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  change cursor%128 < b "vmul_1"
  omega

theorem stepLoopOriginal10_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopOriginal10Ready s v) :
    invLoopOriginal10 (stepLoopOriginal10 rest s cursor v ready).val := by
  let t := (stepLoopOriginal10 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r10_value"=some next := by
    simp [t,stepLoopOriginal10,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoopOriginal10,State.setReg,ready.line]

def finishLoopOriginal10 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopOriginal10Ready s v) : {t : State Word // run (model rest) blockOriginal101 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal101,stageOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoopOriginal10_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopOriginal10Ready s v) (b : RegionName→Nat) (output : 128≤b "vcumsum_2") :
    Safety.traceSafeList (model rest) b blockOriginal101 s := by
  simp [blockOriginal101,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoopOriginal10_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopOriginal10Ready s v) (r : RegionName) (i : Nat) (outside : r≠"vcumsum_2" ∨ 128 ≤ i) :
    (finishLoopOriginal10 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoopOriginal10]
  exact DenseRoundtrip.dense_frame 128 "vcumsum_2" _ _ r i outside

attribute [local irreducible] startLoopOriginal10 stepLoopOriginal10 finishLoopOriginal10 in
theorem executeLoopOriginal10 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 128≤b "vmul_1") (output : 128≤b "vcumsum_2") :
    ∃ out, Trace (model rest) b (stageOriginal10.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"vcumsum_2" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoopOriginal10 rest s
  have first : Trace (model rest) b blockOriginal100 s start.val :=
    ⟨start.property,startLoopOriginal10_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<128) (ok : invLoopOriginal10 t) :
      ∃ u, Trace (model rest) b loopOriginal100 (t.setReg "r10_lane" .nat [] (fun _=>i)) u ∧
        invLoopOriginal10 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoopOriginal10 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoopOriginal10_safe rest t i value ready b inside input⟩,
      stepLoopOriginal10_ready rest t i value ready,by unfold u stepLoopOriginal10; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r10_lane" 128 loopOriginal100 invLoopOriginal10 step start.val (startLoopOriginal10_ready rest s)
  let last := finishLoopOriginal10 rest middle value ready
  have finish : Trace (model rest) b blockOriginal101 middle last.val :=
    ⟨last.property,finishLoopOriginal10_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesOriginal10]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoopOriginal10; rfl
    exact (finishLoopOriginal10_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoopOriginal10
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

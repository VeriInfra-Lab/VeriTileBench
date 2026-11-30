import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedPermutePair (model)
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices List.finRange

structure LoopOriginal5Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r5_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r5_value"=some v

def invLoopOriginal5 (s : State Word) : Prop := ∃ v, LoopOriginal5Ready s v

def startLoopOriginal5 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockOriginal50 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal50,stageOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoopOriginal5_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockOriginal50 s := by
  simp [blockOriginal50,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoopOriginal5_ready (rest : Algebra Word) (s : State Word) : invLoopOriginal5 (startLoopOriginal5 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoopOriginal5,State.setReg]

def stepLoopOriginal5 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopOriginal5Ready s v) :
    {t : State Word // run (model rest) loopOriginal50
      (s.setReg "r5_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopOriginal50,stageOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoopOriginal5_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopOriginal5Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "vto_copy_6") :
    Safety.traceSafeList (model rest) b loopOriginal50
      (s.setReg "r5_lane" .nat [] (fun _=>cursor)) := by
  simp [loopOriginal50,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor*128+i.val < b "vto_copy_6"
  omega

theorem stepLoopOriginal5_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopOriginal5Ready s v) :
    invLoopOriginal5 (stepLoopOriginal5 rest s cursor v ready).val := by
  let t := (stepLoopOriginal5 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r5_value"=some next := by
    simp [t,stepLoopOriginal5,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoopOriginal5,State.setReg,ready.line]

def finishLoopOriginal5 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopOriginal5Ready s v) : {t : State Word // run (model rest) blockOriginal51 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal51,stageOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoopOriginal5_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopOriginal5Ready s v) (b : RegionName→Nat) (output : 128≤b "vsum_3") :
    Safety.traceSafeList (model rest) b blockOriginal51 s := by
  simp [blockOriginal51,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoopOriginal5_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopOriginal5Ready s v) (r : RegionName) (i : Nat) (outside : r≠"vsum_3" ∨ 128 ≤ i) :
    (finishLoopOriginal5 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoopOriginal5]
  exact DenseRoundtrip.dense_frame 128 "vsum_3" _ _ r i outside

attribute [local irreducible] startLoopOriginal5 stepLoopOriginal5 finishLoopOriginal5 in
theorem executeLoopOriginal5 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "vto_copy_6") (output : 128≤b "vsum_3") :
    ∃ out, Trace (model rest) b (stageOriginal5.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"vsum_3" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoopOriginal5 rest s
  have first : Trace (model rest) b blockOriginal50 s start.val :=
    ⟨start.property,startLoopOriginal5_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoopOriginal5 t) :
      ∃ u, Trace (model rest) b loopOriginal50 (t.setReg "r5_lane" .nat [] (fun _=>i)) u ∧
        invLoopOriginal5 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoopOriginal5 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoopOriginal5_safe rest t i value ready b inside input⟩,
      stepLoopOriginal5_ready rest t i value ready,by unfold u stepLoopOriginal5; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r5_lane" 256 loopOriginal50 invLoopOriginal5 step start.val (startLoopOriginal5_ready rest s)
  let last := finishLoopOriginal5 rest middle value ready
  have finish : Trace (model rest) b blockOriginal51 middle last.val :=
    ⟨last.property,finishLoopOriginal5_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesOriginal5]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoopOriginal5; rfl
    exact (finishLoopOriginal5_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoopOriginal5
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

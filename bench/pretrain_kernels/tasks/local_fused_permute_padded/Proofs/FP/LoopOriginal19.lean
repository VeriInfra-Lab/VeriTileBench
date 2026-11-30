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

structure LoopOriginal19Ready (s : State Word) (v : Values Word .int [1856]) : Prop where
  line : s.regs .nat [1856] "r19_z"=some (fun i=>i.1.val)
  value : s.regs .int [1856] "r19_value"=some v

def invLoopOriginal19 (s : State Word) : Prop := ∃ v, LoopOriginal19Ready s v

def startLoopOriginal19 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockOriginal190 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal190,stageOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoopOriginal19_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockOriginal190 s := by
  simp [blockOriginal190,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoopOriginal19_ready (rest : Algebra Word) (s : State Word) : invLoopOriginal19 (startLoopOriginal19 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoopOriginal19,State.setReg]

def stepLoopOriginal19 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [1856]) (ready : LoopOriginal19Ready s v) :
    {t : State Word // run (model rest) loopOriginal190
      (s.setReg "r19_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopOriginal190,stageOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoopOriginal19_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [1856]) (ready : LoopOriginal19Ready s v) (b : RegionName→Nat)
    (inside : cursor<32768) (input : 60817408≤b "vwhere_5") :
    Safety.traceSafeList (model rest) b loopOriginal190
      (s.setReg "r19_lane" .nat [] (fun _=>cursor)) := by
  simp [loopOriginal190,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change i.val*32768+cursor < b "vwhere_5"
  have bounded := i.isLt
  omega

theorem stepLoopOriginal19_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [1856]) (ready : LoopOriginal19Ready s v) :
    invLoopOriginal19 (stepLoopOriginal19 rest s cursor v ready).val := by
  let t := (stepLoopOriginal19 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [1856], t.regs .int [1856] "r19_value"=some next := by
    simp [t,stepLoopOriginal19,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoopOriginal19,State.setReg,ready.line]

def finishLoopOriginal19 (rest : Algebra Word) (s : State Word) (v : Values Word .int [1856])
    (ready : LoopOriginal19Ready s v) : {t : State Word // run (model rest) blockOriginal191 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal191,stageOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoopOriginal19_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [1856])
    (ready : LoopOriginal19Ready s v) (b : RegionName→Nat) (output : 1856≤b "vsum_4") :
    Safety.traceSafeList (model rest) b blockOriginal191 s := by
  simp [blockOriginal191,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoopOriginal19_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [1856])
    (ready : LoopOriginal19Ready s v) (r : RegionName) (i : Nat) (outside : r≠"vsum_4" ∨ 1856 ≤ i) :
    (finishLoopOriginal19 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoopOriginal19]
  exact DenseRoundtrip.dense_frame 1856 "vsum_4" _ _ r i outside

attribute [local irreducible] startLoopOriginal19 stepLoopOriginal19 finishLoopOriginal19 in
theorem executeLoopOriginal19 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 60817408≤b "vwhere_5") (output : 1856≤b "vsum_4") :
    ∃ out, Trace (model rest) b (stageOriginal19.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"vsum_4" ∨ 1856 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoopOriginal19 rest s
  have first : Trace (model rest) b blockOriginal190 s start.val :=
    ⟨start.property,startLoopOriginal19_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<32768) (ok : invLoopOriginal19 t) :
      ∃ u, Trace (model rest) b loopOriginal190 (t.setReg "r19_lane" .nat [] (fun _=>i)) u ∧
        invLoopOriginal19 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoopOriginal19 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoopOriginal19_safe rest t i value ready b inside input⟩,
      stepLoopOriginal19_ready rest t i value ready,by unfold u stepLoopOriginal19; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r19_lane" 32768 loopOriginal190 invLoopOriginal19 step start.val (startLoopOriginal19_ready rest s)
  let last := finishLoopOriginal19 rest middle value ready
  have finish : Trace (model rest) b blockOriginal191 middle last.val :=
    ⟨last.property,finishLoopOriginal19_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesOriginal19]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoopOriginal19; rfl
    exact (finishLoopOriginal19_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoopOriginal19
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

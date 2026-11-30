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

structure Loop2Ready (s : State Word) (v : Values Word .bool [32768]) : Prop where
  line : s.regs .nat [32768] "r2_z"=some (fun i=>i.1.val)
  value : s.regs .bool [32768] "r2_value"=some v

def invLoop2 (s : State Word) : Prop := ∃ v, Loop2Ready s v

def startLoop2 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockOriginal20 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal20,stageOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop2_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockOriginal20 s := by
  simp [blockOriginal20,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop2_ready (rest : Algebra Word) (s : State Word) : invLoop2 (startLoop2 rest s).val := by
  refine ⟨(fun _=>Bool.false),⟨?_,?_⟩⟩
  all_goals simp [startLoop2,State.setReg]

def stepLoop2 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bool [32768]) (ready : Loop2Ready s v) :
    {t : State Word // run (model rest) loopOriginal20
      (s.setReg "r2_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopOriginal20,stageOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop2_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bool [32768]) (ready : Loop2Ready s v) (b : RegionName→Nat)
    (inside : cursor<1) (input : 256≤b "vtopk_index") :
    Safety.traceSafeList (model rest) b loopOriginal20
      (s.setReg "r2_lane" .nat [] (fun _=>cursor)) := by
  simp [loopOriginal20,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change i.val/128%256 < b "vtopk_index"
  omega

theorem stepLoop2_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bool [32768]) (ready : Loop2Ready s v) :
    invLoop2 (stepLoop2 rest s cursor v ready).val := by
  let t := (stepLoop2 rest s cursor v ready).val
  have done : ∃ next : Values Word .bool [32768], t.regs .bool [32768] "r2_value"=some next := by
    simp [t,stepLoop2,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop2,State.setReg,ready.line]

def finishLoop2 (rest : Algebra Word) (s : State Word) (v : Values Word .bool [32768])
    (ready : Loop2Ready s v) : {t : State Word // run (model rest) blockOriginal21 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal21,stageOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop2_safe (rest : Algebra Word) (s : State Word) (v : Values Word .bool [32768])
    (ready : Loop2Ready s v) (b : RegionName→Nat) (output : 32768≤b "vscatter") :
    Safety.traceSafeList (model rest) b blockOriginal21 s := by
  simp [blockOriginal21,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop2_frame (rest : Algebra Word) (s : State Word) (v : Values Word .bool [32768])
    (ready : Loop2Ready s v) (r : RegionName) (i : Nat) (outside : r≠"vscatter" ∨ 32768 ≤ i) :
    (finishLoop2 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop2]
  exact DenseRoundtrip.dense_frame 32768 "vscatter" _ _ r i outside

attribute [local irreducible] startLoop2 stepLoop2 finishLoop2 in
theorem executeLoop2 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 256≤b "vtopk_index") (output : 32768≤b "vscatter") :
    ∃ out, Trace (model rest) b (stageOriginal2.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"vscatter" ∨ 32768 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop2 rest s
  have first : Trace (model rest) b blockOriginal20 s start.val :=
    ⟨start.property,startLoop2_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<1) (ok : invLoop2 t) :
      ∃ u, Trace (model rest) b loopOriginal20 (t.setReg "r2_lane" .nat [] (fun _=>i)) u ∧
        invLoop2 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop2 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop2_safe rest t i value ready b inside input⟩,
      stepLoop2_ready rest t i value ready,by unfold u stepLoop2; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r2_lane" 1 loopOriginal20 invLoop2 step start.val (startLoop2_ready rest s)
  let last := finishLoop2 rest middle value ready
  have finish : Trace (model rest) b blockOriginal21 middle last.val :=
    ⟨last.property,finishLoop2_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesOriginal2]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop2; rfl
    exact (finishLoop2_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop2
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

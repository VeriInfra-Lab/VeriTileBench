import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices List.finRange

structure Loop15Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r15_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r15_value"=some v

def invLoop15 (s : State Word) : Prop := ∃ v, Loop15Ready s v

def startLoop15 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate150 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate150,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop15_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate150 s := by
  simp [blockCandidate150,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop15_ready (rest : Algebra Word) (s : State Word) : invLoop15 (startLoop15 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop15,State.setReg]

def stepLoop15 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop15Ready s v) :
    {t : State Word // run (model rest) loopCandidate150
      (s.setReg "r15_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate150,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop15_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop15Ready s v) (b : RegionName→Nat)
    (inside : cursor<128) (input : 128≤b "candidate_vmul") :
    Safety.traceSafeList (model rest) b loopCandidate150
      (s.setReg "r15_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate150,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  change cursor%128 < b "candidate_vmul"
  omega

theorem stepLoop15_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop15Ready s v) :
    invLoop15 (stepLoop15 rest s cursor v ready).val := by
  let t := (stepLoop15 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r15_value"=some next := by
    simp [t,stepLoop15,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop15,State.setReg,ready.line]

def finishLoop15 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop15Ready s v) : {t : State Word // run (model rest) blockCandidate151 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate151,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop15_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop15Ready s v) (b : RegionName→Nat) (output : 128≤b "candidate_vcumsum") :
    Safety.traceSafeList (model rest) b blockCandidate151 s := by
  simp [blockCandidate151,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop15_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop15Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum" ∨ 128 ≤ i) :
    (finishLoop15 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop15]
  exact DenseRoundtrip.dense_frame 128 "candidate_vcumsum" _ _ r i outside

attribute [local irreducible] startLoop15 stepLoop15 finishLoop15 in
theorem executeLoop15 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 128≤b "candidate_vmul") (output : 128≤b "candidate_vcumsum") :
    ∃ out, Trace (model rest) b (stageCandidate15.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop15 rest s
  have first : Trace (model rest) b blockCandidate150 s start.val :=
    ⟨start.property,startLoop15_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<128) (ok : invLoop15 t) :
      ∃ u, Trace (model rest) b loopCandidate150 (t.setReg "r15_lane" .nat [] (fun _=>i)) u ∧
        invLoop15 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop15 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop15_safe rest t i value ready b inside input⟩,
      stepLoop15_ready rest t i value ready,by unfold u stepLoop15; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r15_lane" 128 loopCandidate150 invLoop15 step start.val (startLoop15_ready rest s)
  let last := finishLoop15 rest middle value ready
  have finish : Trace (model rest) b blockCandidate151 middle last.val :=
    ⟨last.property,finishLoop15_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate15]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop15; rfl
    exact (finishLoop15_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop15
end
end VeriTile.Triton.FP.FusedUnpermutePair

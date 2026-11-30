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

structure LoopCandidate15Ready (s : State Word) (v : Values Word .int [32768]) : Prop where
  line : s.regs .nat [32768] "r15_z"=some (fun i=>i.1.val)
  value : s.regs .int [32768] "r15_value"=some v

def invLoopCandidate15 (s : State Word) : Prop := ∃ v, LoopCandidate15Ready s v

def startLoopCandidate15 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate150 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate150,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoopCandidate15_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate150 s := by
  simp [blockCandidate150,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoopCandidate15_ready (rest : Algebra Word) (s : State Word) : invLoopCandidate15 (startLoopCandidate15 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoopCandidate15,State.setReg]

def stepLoopCandidate15 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : LoopCandidate15Ready s v) :
    {t : State Word // run (model rest) loopCandidate150
      (s.setReg "r15_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate150,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoopCandidate15_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : LoopCandidate15Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "candidate_vto_copy_9") :
    Safety.traceSafeList (model rest) b loopCandidate150
      (s.setReg "r15_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate150,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor%256*128+i.val%128 < b "candidate_vto_copy_9"
  omega

theorem stepLoopCandidate15_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : LoopCandidate15Ready s v) :
    invLoopCandidate15 (stepLoopCandidate15 rest s cursor v ready).val := by
  let t := (stepLoopCandidate15 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [32768], t.regs .int [32768] "r15_value"=some next := by
    simp [t,stepLoopCandidate15,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoopCandidate15,State.setReg,ready.line]

def finishLoopCandidate15 (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : LoopCandidate15Ready s v) : {t : State Word // run (model rest) blockCandidate151 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate151,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoopCandidate15_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : LoopCandidate15Ready s v) (b : RegionName→Nat) (output : 32768≤b "candidate_vcumsum_3") :
    Safety.traceSafeList (model rest) b blockCandidate151 s := by
  simp [blockCandidate151,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoopCandidate15_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : LoopCandidate15Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum_3" ∨ 32768 ≤ i) :
    (finishLoopCandidate15 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoopCandidate15]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vcumsum_3" _ _ r i outside

attribute [local irreducible] startLoopCandidate15 stepLoopCandidate15 finishLoopCandidate15 in
theorem executeLoopCandidate15 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vto_copy_9") (output : 32768≤b "candidate_vcumsum_3") :
    ∃ out, Trace (model rest) b (stageCandidate15.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum_3" ∨ 32768 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoopCandidate15 rest s
  have first : Trace (model rest) b blockCandidate150 s start.val :=
    ⟨start.property,startLoopCandidate15_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoopCandidate15 t) :
      ∃ u, Trace (model rest) b loopCandidate150 (t.setReg "r15_lane" .nat [] (fun _=>i)) u ∧
        invLoopCandidate15 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoopCandidate15 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoopCandidate15_safe rest t i value ready b inside input⟩,
      stepLoopCandidate15_ready rest t i value ready,by unfold u stepLoopCandidate15; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r15_lane" 256 loopCandidate150 invLoopCandidate15 step start.val (startLoopCandidate15_ready rest s)
  let last := finishLoopCandidate15 rest middle value ready
  have finish : Trace (model rest) b blockCandidate151 middle last.val :=
    ⟨last.property,finishLoopCandidate15_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate15]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoopCandidate15; rfl
    exact (finishLoopCandidate15_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoopCandidate15
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

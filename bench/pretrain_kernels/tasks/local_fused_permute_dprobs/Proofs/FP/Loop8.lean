import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedDProbsPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.PermuteProbabilityPair (model signedRemainder)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] TileShape.allIndices List.finRange

structure Loop8Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r8_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r8_value"=some v

def invLoop8 (s : State Word) : Prop := ∃ v, Loop8Ready s v

def startLoop8 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate80 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate80,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop8_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate80 s := by
  simp [blockCandidate80,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop8_ready (rest : Algebra Word) (s : State Word) : invLoop8 (startLoop8 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop8,State.setReg]

def stepLoop8 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop8Ready s v) :
    {t : State Word // run (model rest) loopCandidate80
      (s.setReg "r8_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate80,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop8_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop8Ready s v) (b : RegionName→Nat)
    (inside : cursor<128) (input : 128≤b "candidate_vsum_2") :
    Safety.traceSafeList (model rest) b loopCandidate80
      (s.setReg "r8_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate80,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  change cursor%128 < b "candidate_vsum_2"
  omega

theorem stepLoop8_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop8Ready s v) :
    invLoop8 (stepLoop8 rest s cursor v ready).val := by
  let t := (stepLoop8 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r8_value"=some next := by
    simp [t,stepLoop8,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop8,State.setReg,ready.line]

def finishLoop8 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop8Ready s v) : {t : State Word // run (model rest) blockCandidate81 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate81,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop8_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop8Ready s v) (b : RegionName→Nat) (output : 128≤b "candidate_vcumsum") :
    Safety.traceSafeList (model rest) b blockCandidate81 s := by
  simp [blockCandidate81,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop8_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop8Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum" ∨ 128 ≤ i) :
    (finishLoop8 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop8]
  exact DenseRoundtrip.dense_frame 128 "candidate_vcumsum" _ _ r i outside

attribute [local irreducible] startLoop8 stepLoop8 finishLoop8 in
theorem executeLoop8 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 128≤b "candidate_vsum_2") (output : 128≤b "candidate_vcumsum") :
    ∃ out, Trace (model rest) b (stageCandidate8.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop8 rest s
  have first : Trace (model rest) b blockCandidate80 s start.val :=
    ⟨start.property,startLoop8_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<128) (ok : invLoop8 t) :
      ∃ u, Trace (model rest) b loopCandidate80 (t.setReg "r8_lane" .nat [] (fun _=>i)) u ∧
        invLoop8 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop8 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop8_safe rest t i value ready b inside input⟩,
      stepLoop8_ready rest t i value ready,by unfold u stepLoop8; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r8_lane" 128 loopCandidate80 invLoop8 step start.val (startLoop8_ready rest s)
  let last := finishLoop8 rest middle value ready
  have finish : Trace (model rest) b blockCandidate81 middle last.val :=
    ⟨last.property,finishLoop8_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate8]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop8; rfl
    exact (finishLoop8_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop8
end
end VeriTile.Triton.FP.FusedDProbsPair

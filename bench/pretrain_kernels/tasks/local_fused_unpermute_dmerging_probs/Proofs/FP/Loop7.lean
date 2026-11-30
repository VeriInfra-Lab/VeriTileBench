import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.FusedDMergingPair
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

structure Loop7Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r7_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r7_value"=some v

def invLoop7 (s : State Word) : Prop := ∃ v, Loop7Ready s v

def startLoop7 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate70 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate70,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop7_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate70 s := by
  simp [blockCandidate70,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop7_ready (rest : Algebra Word) (s : State Word) : invLoop7 (startLoop7 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop7,State.setReg]

def stepLoop7 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop7Ready s v) :
    {t : State Word // run (model rest) loopCandidate70
      (s.setReg "r7_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate70,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop7_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop7Ready s v) (b : RegionName→Nat)
    (inside : cursor<128) (input : 128≤b "candidate_vsum_2") :
    Safety.traceSafeList (model rest) b loopCandidate70
      (s.setReg "r7_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate70,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  exact (Nat.mod_lt cursor (by decide : 0 < 128)).trans_le input

theorem stepLoop7_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop7Ready s v) :
    invLoop7 (stepLoop7 rest s cursor v ready).val := by
  let t := (stepLoop7 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r7_value"=some next := by
    simp [t,stepLoop7,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop7,State.setReg,ready.line]

def finishLoop7 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop7Ready s v) : {t : State Word // run (model rest) blockCandidate71 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate71,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop7_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop7Ready s v) (b : RegionName→Nat) (output : 128≤b "candidate_vcumsum") :
    Safety.traceSafeList (model rest) b blockCandidate71 s := by
  simp [blockCandidate71,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop7_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop7Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum" ∨ 128 ≤ i) :
    (finishLoop7 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop7]
  exact DenseRoundtrip.dense_frame 128 "candidate_vcumsum" _ _ r i outside

attribute [local irreducible] startLoop7 stepLoop7 finishLoop7 in
theorem executeLoop7 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 128≤b "candidate_vsum_2") (output : 128≤b "candidate_vcumsum") :
    ∃ out, Trace (model rest) b (stageCandidate7.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop7 rest s
  have first : Trace (model rest) b blockCandidate70 s start.val :=
    ⟨start.property,startLoop7_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<128) (ok : invLoop7 t) :
      ∃ u, Trace (model rest) b loopCandidate70 (t.setReg "r7_lane" .nat [] (fun _=>i)) u ∧
        invLoop7 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop7 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop7_safe rest t i value ready b inside input⟩,
      stepLoop7_ready rest t i value ready,by unfold u stepLoop7; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r7_lane" 128 loopCandidate70 invLoop7 step start.val (startLoop7_ready rest s)
  let last := finishLoop7 rest middle value ready
  have finish : Trace (model rest) b blockCandidate71 middle last.val :=
    ⟨last.property,finishLoop7_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate7]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop7; rfl
    exact (finishLoop7_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop7
end
end VeriTile.Triton.FP.FusedDMergingPair

import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedWeightedPair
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

structure Loop10Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r10_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r10_value"=some v

def invLoop10 (s : State Word) : Prop := ∃ v, Loop10Ready s v

def startLoop10 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate100 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate100,stageCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop10_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate100 s := by
  simp [blockCandidate100,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop10_ready (rest : Algebra Word) (s : State Word) : invLoop10 (startLoop10 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop10,State.setReg]

def stepLoop10 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop10Ready s v) :
    {t : State Word // run (model rest) loopCandidate100
      (s.setReg "r10_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate100,stageCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop10_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop10Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "candidate_vto_copy_4") :
    Safety.traceSafeList (model rest) b loopCandidate100
      (s.setReg "r10_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate100,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor*128+i.val < b "candidate_vto_copy_4"
  omega

theorem stepLoop10_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop10Ready s v) :
    invLoop10 (stepLoop10 rest s cursor v ready).val := by
  let t := (stepLoop10 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r10_value"=some next := by
    simp [t,stepLoop10,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop10,State.setReg,ready.line]

def finishLoop10 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop10Ready s v) : {t : State Word // run (model rest) blockCandidate101 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate101,stageCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop10_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop10Ready s v) (b : RegionName→Nat) (output : 128≤b "candidate_vsum_2") :
    Safety.traceSafeList (model rest) b blockCandidate101 s := by
  simp [blockCandidate101,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop10_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop10Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_2" ∨ 128 ≤ i) :
    (finishLoop10 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop10]
  exact DenseRoundtrip.dense_frame 128 "candidate_vsum_2" _ _ r i outside

attribute [local irreducible] startLoop10 stepLoop10 finishLoop10 in
theorem executeLoop10 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vto_copy_4") (output : 128≤b "candidate_vsum_2") :
    ∃ out, Trace (model rest) b (stageCandidate10.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vsum_2" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop10 rest s
  have first : Trace (model rest) b blockCandidate100 s start.val :=
    ⟨start.property,startLoop10_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoop10 t) :
      ∃ u, Trace (model rest) b loopCandidate100 (t.setReg "r10_lane" .nat [] (fun _=>i)) u ∧
        invLoop10 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop10 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop10_safe rest t i value ready b inside input⟩,
      stepLoop10_ready rest t i value ready,by unfold u stepLoop10; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r10_lane" 256 loopCandidate100 invLoop10 step start.val (startLoop10_ready rest s)
  let last := finishLoop10 rest middle value ready
  have finish : Trace (model rest) b blockCandidate101 middle last.val :=
    ⟨last.property,finishLoop10_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate10]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop10; rfl
    exact (finishLoop10_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop10
end
end VeriTile.Triton.FP.FusedWeightedPair

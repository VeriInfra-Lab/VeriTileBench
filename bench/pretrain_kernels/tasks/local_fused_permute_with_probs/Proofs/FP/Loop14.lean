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

structure Loop14Ready (s : State Word) (v : Values Word .int [32768]) : Prop where
  line : s.regs .nat [32768] "r14_z"=some (fun i=>i.1.val)
  value : s.regs .int [32768] "r14_value"=some v

def invLoop14 (s : State Word) : Prop := ∃ v, Loop14Ready s v

def startLoop14 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate140 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate140,stageCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop14_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate140 s := by
  simp [blockCandidate140,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop14_ready (rest : Algebra Word) (s : State Word) : invLoop14 (startLoop14 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop14,State.setReg]

def stepLoop14 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop14Ready s v) :
    {t : State Word // run (model rest) loopCandidate140
      (s.setReg "r14_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate140,stageCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop14_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop14Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "candidate_vto_copy_5") :
    Safety.traceSafeList (model rest) b loopCandidate140
      (s.setReg "r14_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate140,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor%256*128+i.val%128 < b "candidate_vto_copy_5"
  omega

theorem stepLoop14_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop14Ready s v) :
    invLoop14 (stepLoop14 rest s cursor v ready).val := by
  let t := (stepLoop14 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [32768], t.regs .int [32768] "r14_value"=some next := by
    simp [t,stepLoop14,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop14,State.setReg,ready.line]

def finishLoop14 (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop14Ready s v) : {t : State Word // run (model rest) blockCandidate141 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate141,stageCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop14_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop14Ready s v) (b : RegionName→Nat) (output : 32768≤b "candidate_vcumsum_1") :
    Safety.traceSafeList (model rest) b blockCandidate141 s := by
  simp [blockCandidate141,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop14_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop14Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum_1" ∨ 32768 ≤ i) :
    (finishLoop14 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop14]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vcumsum_1" _ _ r i outside

attribute [local irreducible] startLoop14 stepLoop14 finishLoop14 in
theorem executeLoop14 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vto_copy_5") (output : 32768≤b "candidate_vcumsum_1") :
    ∃ out, Trace (model rest) b (stageCandidate14.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum_1" ∨ 32768 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop14 rest s
  have first : Trace (model rest) b blockCandidate140 s start.val :=
    ⟨start.property,startLoop14_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoop14 t) :
      ∃ u, Trace (model rest) b loopCandidate140 (t.setReg "r14_lane" .nat [] (fun _=>i)) u ∧
        invLoop14 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop14 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop14_safe rest t i value ready b inside input⟩,
      stepLoop14_ready rest t i value ready,by unfold u stepLoop14; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r14_lane" 256 loopCandidate140 invLoop14 step start.val (startLoop14_ready rest s)
  let last := finishLoop14 rest middle value ready
  have finish : Trace (model rest) b blockCandidate141 middle last.val :=
    ⟨last.property,finishLoop14_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate14]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop14; rfl
    exact (finishLoop14_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop14
end
end VeriTile.Triton.FP.FusedWeightedPair

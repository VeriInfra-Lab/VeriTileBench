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

structure LoopCandidate7Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r7_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r7_value"=some v

def invLoopCandidate7 (s : State Word) : Prop := ∃ v, LoopCandidate7Ready s v

def startLoopCandidate7 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate70 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate70,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoopCandidate7_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate70 s := by
  simp [blockCandidate70,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoopCandidate7_ready (rest : Algebra Word) (s : State Word) : invLoopCandidate7 (startLoopCandidate7 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoopCandidate7,State.setReg]

def stepLoopCandidate7 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopCandidate7Ready s v) :
    {t : State Word // run (model rest) loopCandidate70
      (s.setReg "r7_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate70,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoopCandidate7_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopCandidate7Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "candidate_vto_copy_8") :
    Safety.traceSafeList (model rest) b loopCandidate70
      (s.setReg "r7_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate70,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor*128+i.val < b "candidate_vto_copy_8"
  omega

theorem stepLoopCandidate7_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopCandidate7Ready s v) :
    invLoopCandidate7 (stepLoopCandidate7 rest s cursor v ready).val := by
  let t := (stepLoopCandidate7 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r7_value"=some next := by
    simp [t,stepLoopCandidate7,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoopCandidate7,State.setReg,ready.line]

def finishLoopCandidate7 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopCandidate7Ready s v) : {t : State Word // run (model rest) blockCandidate71 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate71,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoopCandidate7_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopCandidate7Ready s v) (b : RegionName→Nat) (output : 128≤b "candidate_vsum_3") :
    Safety.traceSafeList (model rest) b blockCandidate71 s := by
  simp [blockCandidate71,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoopCandidate7_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopCandidate7Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_3" ∨ 128 ≤ i) :
    (finishLoopCandidate7 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoopCandidate7]
  exact DenseRoundtrip.dense_frame 128 "candidate_vsum_3" _ _ r i outside

attribute [local irreducible] startLoopCandidate7 stepLoopCandidate7 finishLoopCandidate7 in
theorem executeLoopCandidate7 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vto_copy_8") (output : 128≤b "candidate_vsum_3") :
    ∃ out, Trace (model rest) b (stageCandidate7.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vsum_3" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoopCandidate7 rest s
  have first : Trace (model rest) b blockCandidate70 s start.val :=
    ⟨start.property,startLoopCandidate7_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoopCandidate7 t) :
      ∃ u, Trace (model rest) b loopCandidate70 (t.setReg "r7_lane" .nat [] (fun _=>i)) u ∧
        invLoopCandidate7 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoopCandidate7 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoopCandidate7_safe rest t i value ready b inside input⟩,
      stepLoopCandidate7_ready rest t i value ready,by unfold u stepLoopCandidate7; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r7_lane" 256 loopCandidate70 invLoopCandidate7 step start.val (startLoopCandidate7_ready rest s)
  let last := finishLoopCandidate7 rest middle value ready
  have finish : Trace (model rest) b blockCandidate71 middle last.val :=
    ⟨last.property,finishLoopCandidate7_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate7]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoopCandidate7; rfl
    exact (finishLoopCandidate7_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoopCandidate7
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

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

structure Loop6Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r6_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r6_value"=some v

def invLoop6 (s : State Word) : Prop := ∃ v, Loop6Ready s v

def startLoop6 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate60 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate60,stageCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop6_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate60 s := by
  simp [blockCandidate60,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop6_ready (rest : Algebra Word) (s : State Word) : invLoop6 (startLoop6 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop6,State.setReg]

def stepLoop6 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop6Ready s v) :
    {t : State Word // run (model rest) loopCandidate60
      (s.setReg "r6_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate60,stageCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop6_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop6Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "candidate_vto_copy_3") :
    Safety.traceSafeList (model rest) b loopCandidate60
      (s.setReg "r6_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate60,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor*128+i.val < b "candidate_vto_copy_3"
  omega

theorem stepLoop6_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : Loop6Ready s v) :
    invLoop6 (stepLoop6 rest s cursor v ready).val := by
  let t := (stepLoop6 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r6_value"=some next := by
    simp [t,stepLoop6,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop6,State.setReg,ready.line]

def finishLoop6 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop6Ready s v) : {t : State Word // run (model rest) blockCandidate61 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate61,stageCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop6_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop6Ready s v) (b : RegionName→Nat) (output : 128≤b "candidate_vsum_2") :
    Safety.traceSafeList (model rest) b blockCandidate61 s := by
  simp [blockCandidate61,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop6_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : Loop6Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_2" ∨ 128 ≤ i) :
    (finishLoop6 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop6]
  exact DenseRoundtrip.dense_frame 128 "candidate_vsum_2" _ _ r i outside

attribute [local irreducible] startLoop6 stepLoop6 finishLoop6 in
theorem executeLoop6 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vto_copy_3") (output : 128≤b "candidate_vsum_2") :
    ∃ out, Trace (model rest) b (stageCandidate6.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vsum_2" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop6 rest s
  have first : Trace (model rest) b blockCandidate60 s start.val :=
    ⟨start.property,startLoop6_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoop6 t) :
      ∃ u, Trace (model rest) b loopCandidate60 (t.setReg "r6_lane" .nat [] (fun _=>i)) u ∧
        invLoop6 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop6 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop6_safe rest t i value ready b inside input⟩,
      stepLoop6_ready rest t i value ready,by unfold u stepLoop6; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r6_lane" 256 loopCandidate60 invLoop6 step start.val (startLoop6_ready rest s)
  let last := finishLoop6 rest middle value ready
  have finish : Trace (model rest) b blockCandidate61 middle last.val :=
    ⟨last.property,finishLoop6_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate6]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop6; rfl
    exact (finishLoop6_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop6
end
end VeriTile.Triton.FP.FusedDMergingPair

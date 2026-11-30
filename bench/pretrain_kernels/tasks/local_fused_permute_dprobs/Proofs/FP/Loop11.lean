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

structure Loop11Ready (s : State Word) (v : Values Word .int [32768]) : Prop where
  line : s.regs .nat [32768] "r11_z"=some (fun i=>i.1.val)
  value : s.regs .int [32768] "r11_value"=some v

def invLoop11 (s : State Word) : Prop := ∃ v, Loop11Ready s v

def startLoop11 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate110 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate110,stageCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop11_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate110 s := by
  simp [blockCandidate110,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop11_ready (rest : Algebra Word) (s : State Word) : invLoop11 (startLoop11 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop11,State.setReg]

def stepLoop11 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop11Ready s v) :
    {t : State Word // run (model rest) loopCandidate110
      (s.setReg "r11_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate110,stageCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop11_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop11Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "candidate_vto_copy_7") :
    Safety.traceSafeList (model rest) b loopCandidate110
      (s.setReg "r11_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate110,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor%256*128+i.val%128 < b "candidate_vto_copy_7"
  omega

theorem stepLoop11_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop11Ready s v) :
    invLoop11 (stepLoop11 rest s cursor v ready).val := by
  let t := (stepLoop11 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [32768], t.regs .int [32768] "r11_value"=some next := by
    simp [t,stepLoop11,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop11,State.setReg,ready.line]

def finishLoop11 (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop11Ready s v) : {t : State Word // run (model rest) blockCandidate111 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate111,stageCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop11_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop11Ready s v) (b : RegionName→Nat) (output : 32768≤b "candidate_vcumsum_1") :
    Safety.traceSafeList (model rest) b blockCandidate111 s := by
  simp [blockCandidate111,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop11_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop11Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum_1" ∨ 32768 ≤ i) :
    (finishLoop11 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop11]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vcumsum_1" _ _ r i outside

attribute [local irreducible] startLoop11 stepLoop11 finishLoop11 in
theorem executeLoop11 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vto_copy_7") (output : 32768≤b "candidate_vcumsum_1") :
    ∃ out, Trace (model rest) b (stageCandidate11.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum_1" ∨ 32768 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop11 rest s
  have first : Trace (model rest) b blockCandidate110 s start.val :=
    ⟨start.property,startLoop11_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoop11 t) :
      ∃ u, Trace (model rest) b loopCandidate110 (t.setReg "r11_lane" .nat [] (fun _=>i)) u ∧
        invLoop11 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop11 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop11_safe rest t i value ready b inside input⟩,
      stepLoop11_ready rest t i value ready,by unfold u stepLoop11; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r11_lane" 256 loopCandidate110 invLoop11 step start.val (startLoop11_ready rest s)
  let last := finishLoop11 rest middle value ready
  have finish : Trace (model rest) b blockCandidate111 middle last.val :=
    ⟨last.property,finishLoop11_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate11]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop11; rfl
    exact (finishLoop11_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop11
end
end VeriTile.Triton.FP.FusedDProbsPair

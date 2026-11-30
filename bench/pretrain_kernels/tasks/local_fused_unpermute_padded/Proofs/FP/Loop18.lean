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

structure Loop18Ready (s : State Word) (v : Values Word .int [32768]) : Prop where
  line : s.regs .nat [32768] "r18_z"=some (fun i=>i.1.val)
  value : s.regs .int [32768] "r18_value"=some v

def invLoop18 (s : State Word) : Prop := ∃ v, Loop18Ready s v

def startLoop18 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate180 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate180,stageCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoop18_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate180 s := by
  simp [blockCandidate180,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoop18_ready (rest : Algebra Word) (s : State Word) : invLoop18 (startLoop18 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoop18,State.setReg]

def stepLoop18 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop18Ready s v) :
    {t : State Word // run (model rest) loopCandidate180
      (s.setReg "r18_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate180,stageCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoop18_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop18Ready s v) (b : RegionName→Nat)
    (inside : cursor<256) (input : 32768≤b "candidate_vto_copy_5") :
    Safety.traceSafeList (model rest) b loopCandidate180
      (s.setReg "r18_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate180,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change cursor%256*128+i.val%128 < b "candidate_vto_copy_5"
  omega

theorem stepLoop18_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [32768]) (ready : Loop18Ready s v) :
    invLoop18 (stepLoop18 rest s cursor v ready).val := by
  let t := (stepLoop18 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [32768], t.regs .int [32768] "r18_value"=some next := by
    simp [t,stepLoop18,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoop18,State.setReg,ready.line]

def finishLoop18 (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop18Ready s v) : {t : State Word // run (model rest) blockCandidate181 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate181,stageCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoop18_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop18Ready s v) (b : RegionName→Nat) (output : 32768≤b "candidate_vcumsum_1") :
    Safety.traceSafeList (model rest) b blockCandidate181 s := by
  simp [blockCandidate181,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoop18_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [32768])
    (ready : Loop18Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum_1" ∨ 32768 ≤ i) :
    (finishLoop18 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoop18]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vcumsum_1" _ _ r i outside

attribute [local irreducible] startLoop18 stepLoop18 finishLoop18 in
theorem executeLoop18 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 32768≤b "candidate_vto_copy_5") (output : 32768≤b "candidate_vcumsum_1") :
    ∃ out, Trace (model rest) b (stageCandidate18.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum_1" ∨ 32768 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoop18 rest s
  have first : Trace (model rest) b blockCandidate180 s start.val :=
    ⟨start.property,startLoop18_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<256) (ok : invLoop18 t) :
      ∃ u, Trace (model rest) b loopCandidate180 (t.setReg "r18_lane" .nat [] (fun _=>i)) u ∧
        invLoop18 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoop18 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoop18_safe rest t i value ready b inside input⟩,
      stepLoop18_ready rest t i value ready,by unfold u stepLoop18; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r18_lane" 256 loopCandidate180 invLoop18 step start.val (startLoop18_ready rest s)
  let last := finishLoop18 rest middle value ready
  have finish : Trace (model rest) b blockCandidate181 middle last.val :=
    ⟨last.property,finishLoop18_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate18]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoop18; rfl
    exact (finishLoop18_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoop18
end
end VeriTile.Triton.FP.FusedUnpermutePair

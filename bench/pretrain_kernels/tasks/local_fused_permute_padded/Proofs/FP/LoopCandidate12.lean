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

structure LoopCandidate12Ready (s : State Word) (v : Values Word .int [128]) : Prop where
  line : s.regs .nat [128] "r12_z"=some (fun i=>i.1.val)
  value : s.regs .int [128] "r12_value"=some v

def invLoopCandidate12 (s : State Word) : Prop := ∃ v, LoopCandidate12Ready s v

def startLoopCandidate12 (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate120 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate120,stageCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem startLoopCandidate12_safe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate120 s := by
  simp [blockCandidate120,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem startLoopCandidate12_ready (rest : Algebra Word) (s : State Word) : invLoopCandidate12 (startLoopCandidate12 rest s).val := by
  refine ⟨(fun _=>0),⟨?_,?_⟩⟩
  all_goals simp [startLoopCandidate12,State.setReg]

def stepLoopCandidate12 (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopCandidate12Ready s v) :
    {t : State Word // run (model rest) loopCandidate120
      (s.setReg "r12_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate120,stageCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem stepLoopCandidate12_safe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopCandidate12Ready s v) (b : RegionName→Nat)
    (inside : cursor<128) (input : 128≤b "candidate_vmul_1") :
    Safety.traceSafeList (model rest) b loopCandidate120
      (s.setReg "r12_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate120,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  change cursor%128 < b "candidate_vmul_1"
  omega

theorem stepLoopCandidate12_ready (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .int [128]) (ready : LoopCandidate12Ready s v) :
    invLoopCandidate12 (stepLoopCandidate12 rest s cursor v ready).val := by
  let t := (stepLoopCandidate12 rest s cursor v ready).val
  have done : ∃ next : Values Word .int [128], t.regs .int [128] "r12_value"=some next := by
    simp [t,stepLoopCandidate12,State.setReg]
  obtain ⟨next,eq⟩ := done
  refine ⟨next,⟨?_,eq⟩⟩
  simp [t,stepLoopCandidate12,State.setReg,ready.line]

def finishLoopCandidate12 (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopCandidate12Ready s v) : {t : State Word // run (model rest) blockCandidate121 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate121,stageCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem finishLoopCandidate12_safe (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopCandidate12Ready s v) (b : RegionName→Nat) (output : 128≤b "candidate_vcumsum_2") :
    Safety.traceSafeList (model rest) b blockCandidate121 s := by
  simp [blockCandidate121,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem finishLoopCandidate12_frame (rest : Algebra Word) (s : State Word) (v : Values Word .int [128])
    (ready : LoopCandidate12Ready s v) (r : RegionName) (i : Nat) (outside : r≠"candidate_vcumsum_2" ∨ 128 ≤ i) :
    (finishLoopCandidate12 rest s v ready).val.mem r i=s.mem r i := by
  simp only [finishLoopCandidate12]
  exact DenseRoundtrip.dense_frame 128 "candidate_vcumsum_2" _ _ r i outside

attribute [local irreducible] startLoopCandidate12 stepLoopCandidate12 finishLoopCandidate12 in
theorem executeLoopCandidate12 (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 128≤b "candidate_vmul_1") (output : 128≤b "candidate_vcumsum_2") :
    ∃ out, Trace (model rest) b (stageCandidate12.surfaceBody) s out ∧
      ∀ (r : RegionName) (i : Nat), r≠"candidate_vcumsum_2" ∨ 128 ≤ i → out.mem r i=s.mem r i := by
  let start := startLoopCandidate12 rest s
  have first : Trace (model rest) b blockCandidate120 s start.val :=
    ⟨start.property,startLoopCandidate12_safe rest s b⟩
  have step (i : Nat) (t : State Word) (inside : i<128) (ok : invLoopCandidate12 t) :
      ∃ u, Trace (model rest) b loopCandidate120 (t.setReg "r12_lane" .nat [] (fun _=>i)) u ∧
        invLoopCandidate12 u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := stepLoopCandidate12 rest t i value ready
    exact ⟨u.val,⟨u.property,stepLoopCandidate12_safe rest t i value ready b inside input⟩,
      stepLoopCandidate12_ready rest t i value ready,by unfold u stepLoopCandidate12; rfl⟩
  obtain ⟨middle,loop,⟨value,ready⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r12_lane" 128 loopCandidate120 invLoopCandidate12 step start.val (startLoopCandidate12_ready rest s)
  let last := finishLoopCandidate12 rest middle value ready
  have finish : Trace (model rest) b blockCandidate121 middle last.val :=
    ⟨last.property,finishLoopCandidate12_safe rest middle value ready b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate12]
    exact (first.concat loop).concat finish
  · intro r i kept
    have base : start.val.mem=s.mem := by unfold start startLoopCandidate12; rfl
    exact (finishLoopCandidate12_frame rest middle value ready r i kept).trans
      (congrArg (fun m=>m r i) (memory.trans base))

#axiomsClean executeLoopCandidate12
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

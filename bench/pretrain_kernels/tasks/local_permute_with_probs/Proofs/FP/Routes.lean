import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

structure Scatter2Ready (s : State Word) (v : Values Word .bool [32768]) : Prop where
  line : s.regs .nat [32768] "r2_z"=some (fun i=>i.1.val)
  value : s.regs .bool [32768] "r2_value"=some v

def scatter2Invariant (s : State Word) : Prop :=
  ∃ v, Scatter2Ready s v

def scatter2Start (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate20 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate20,stageCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem scatter2StartSafe (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate20 s := by
  simp [blockCandidate20,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]

theorem scatter2StartReady (rest : Algebra Word) (s : State Word)
     :
    scatter2Invariant (scatter2Start rest s).val := by
  refine ⟨(fun _=>Bool.false),⟨?_,?_⟩⟩
  all_goals simp [scatter2Start,State.setReg]

def scatter2Step (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bool [32768]) (ready : Scatter2Ready s v) :
    {t : State Word // run (model rest) loopCandidate20
      (s.setReg "r2_lane" .nat [] (fun _=>cursor))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate20,stageCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter2StepSafe (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bool [32768]) (ready : Scatter2Ready s v) (b : RegionName→Nat)
    (input : 1536≤b "candidate_vtopk_index") :
    Safety.traceSafeList (model rest) b loopCandidate20 (s.setReg "r2_lane" .nat [] (fun _=>cursor)) := by
  simp [loopCandidate20,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  change i.val/128%256*6+cursor%6 < b "candidate_vtopk_index"
  omega

theorem scatter2StepReady (rest : Algebra Word) (s : State Word) (cursor : Nat)
    (v : Values Word .bool [32768]) (ready : Scatter2Ready s v) :
    scatter2Invariant (scatter2Step rest s cursor v ready).val := by
  let out := (scatter2Step rest s cursor v ready).val
  have done : ∃ value : Values Word .bool [32768], out.regs .bool [32768] "r2_value"=some value := by
    simp [out,scatter2Step,State.setReg]
  obtain ⟨value,e⟩ := done
  refine ⟨value,⟨?_,e⟩⟩
  simp [out,scatter2Step,State.setReg,ready.line]

def scatter2Finish (rest : Algebra Word) (s : State Word) (v : Values Word .bool [32768])
    (ready : Scatter2Ready s v) :
    {t : State Word // run (model rest) blockCandidate21 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate21,stageCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  rfl

theorem scatter2FinishSafe (rest : Algebra Word) (s : State Word) (v : Values Word .bool [32768])
    (ready : Scatter2Ready s v) (b : RegionName→Nat) (out : 32768≤b "candidate_vscatter") :
    Safety.traceSafeList (model rest) b blockCandidate21 s := by
  simp [blockCandidate21,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.line,ready.value]
  intro i
  exact i.isLt.trans_le out

theorem scatter2Frame (rest : Algebra Word) (s : State Word) (v : Values Word .bool [32768])
    (ready : Scatter2Ready s v) (q : RegionName) (i : Nat) (outside : q≠"candidate_vscatter" ∨ 32768 ≤ i) :
    (scatter2Finish rest s v ready).val.mem q i=s.mem q i := by
  simp only [scatter2Finish]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vscatter" _ _ q i outside

attribute [local irreducible] scatter2Start scatter2Step scatter2Finish in
theorem scatter2Execution (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (input : 1536≤b "candidate_vtopk_index") (output : 32768≤b "candidate_vscatter") :
    ∃ out, Trace (model rest) b (stageCandidate2.surfaceBody) s out ∧
      ∀ (q : RegionName) (i : Nat), q≠"candidate_vscatter" ∨ 32768 ≤ i → out.mem q i=s.mem q i := by
  let start := scatter2Start rest s
  have first : Trace (model rest) b blockCandidate20 s start.val :=
    ⟨start.property,scatter2StartSafe rest s b⟩
  have step (i : Nat) (t : State Word) (bounded : i<6) (ok : scatter2Invariant t) :
      ∃ u, Trace (model rest) b loopCandidate20 (t.setReg "r2_lane" .nat [] (fun _=>i)) u ∧
        scatter2Invariant u ∧ u.mem=t.mem := by
    obtain ⟨value,ready⟩ := ok
    let u := scatter2Step rest t i value ready
    exact ⟨u.val,⟨u.property,scatter2StepSafe rest t i value ready b input⟩,
      scatter2StepReady rest t i value ready,by unfold u scatter2Step; rfl⟩
  obtain ⟨middle,arches,⟨acc,proof⟩,memory⟩ := verifiedLoopStmt
    (model rest) b "r2_lane" 6 loopCandidate20 scatter2Invariant step start.val
    (scatter2StartReady rest s )
  let last := scatter2Finish rest middle acc proof
  have finish : Trace (model rest) b blockCandidate21 middle last.val :=
    ⟨last.property,scatter2FinishSafe rest middle acc proof b output⟩
  refine ⟨last.val,?_,?_⟩
  · rw [piecesCandidate2]
    exact (first.concat arches).concat finish
  · intro q i out
    have base : start.val.mem=s.mem := by unfold start scatter2Start; rfl
    exact (scatter2Frame rest middle acc proof q i out).trans (congrArg (fun m=>m q i) (memory.trans base))

#axiomsClean scatter2StartReady
#axiomsClean scatter2StepSafe
#axiomsClean scatter2StepReady
#axiomsClean scatter2Execution
end
end VeriTile.Triton.FP.PermuteProbabilityPair

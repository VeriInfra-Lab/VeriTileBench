import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

structure Rank5Ready (s : State Word) (values : Values Word .bool [1, 32768])
    (rank : Values Word .int [32768,32768]) : Prop where
  rows : s.regs .nat [32768] "r5_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [32768] "r5_lane"=some (fun i=>i.1.val)
  values : s.regs .bool [1, 32768] "r5_row_values"=some values
  rank : s.regs .int [32768,32768] "r5_rank"=some rank

def rank5Ready (s : State Word) : Prop :=
  ∃ values rank, Rank5Ready s values rank

def rank5Start (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (profile rest) blockCandidate50 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate50,stageCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem rank5StartReady (rest : Algebra Word) (s : State Word) :
    rank5Ready (rank5Start rest s).val := by
  let t := (rank5Start rest s).val
  have row : ∃ v : Values Word .bool [1, 32768], t.regs .bool [1, 32768] "r5_row_values"=some v := by
    simp [t,rank5Start,State.setReg]
  have column : t.regs .nat [32768] "r5_lane"=some (fun i=>i.1.val) := by
    simp [t,rank5Start,State.setReg]
  have line : t.regs .nat [32768] "r5_z"=some (fun i=>i.1.val) := by
    simp [t,rank5Start,State.setReg]
  have rank : t.regs .int [32768,32768] "r5_rank"=some (fun _=>0) := by
    simp [t,rank5Start,State.setReg]
  obtain ⟨values,atValues⟩ := row
  exact ⟨values,_,⟨line,column,atValues,rank⟩⟩

theorem rank5StartSafe (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") :
    Safety.traceSafeList (profile rest) b blockCandidate50 s := by
  simp [blockCandidate50,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  intro i
  have hi := i.isLt
  change i.val%256*128+(i.val/256)%128 < b "candidate_vscatter"
  omega

def rank5Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank5Ready s values rank) :
    {t : State Word // run (profile rest) loopCandidate50
      (s.setReg "r5_other" .nat [] (fun _=>idx))=some t} := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate50,stageCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,hv,hr,hz,hl]
  rfl

theorem rank5StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank5Ready s values rank) :
    rank5Ready (rank5Step rest s idx values rank h).val := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  let t := (rank5Step rest s idx values rank h).val
  have finished : ∃ v : Values Word .int [32768,32768], t.regs .int [32768,32768] "r5_rank"=some v := by
    simp [t,rank5Step,State.setReg,hv,hr,hz,hl]
  obtain ⟨rankOut,atRank⟩ := finished
  refine ⟨values,rankOut,⟨?_,?_,?_,atRank⟩⟩
  all_goals simp [rank5Step,State.setReg,hv,hr,hz,hl]

theorem rank5StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank5Ready s values rank) (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") :
    Safety.traceSafeList (profile rest) b loopCandidate50
      (s.setReg "r5_other" .nat [] (fun _=>idx)) := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  simp [loopCandidate50,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,hv,hr,hz,hl]
  change idx%256*128+(idx/256)%128 < b "candidate_vscatter"
  omega

attribute [local irreducible] rank5Step in
theorem rank5Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (cap : 32768≤b "candidate_vscatter") (ready : rank5Ready s) :
    ∃ out, Trace (profile rest) b [.forRangeDyn "r5_other" (.constNat 0) (.constNat 32768)
      (.constNat 1) loopCandidate50] s out ∧ rank5Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ (rank5Ready) _ s ready
  intro i t _ next
  obtain ⟨value,rank,proof⟩ := next
  let out := rank5Step rest t i value rank proof
  have frame : out.val.mem=t.mem := by unfold out rank5Step; rfl
  exact ⟨out.val,⟨out.property,rank5StepSafe rest t i value rank proof b cap⟩,
    rank5StepReady rest t i value rank proof,frame⟩

#axiomsClean rank5StartReady
#axiomsClean rank5StartSafe
#axiomsClean rank5StepReady
#axiomsClean rank5StepSafe
#axiomsClean rank5Loop
end
end VeriTile.Triton.FP.PermutePair

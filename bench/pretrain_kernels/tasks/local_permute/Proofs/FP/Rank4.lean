import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

structure Rank4Ready (s : State Word) (values : Values Word .bool [1, 32768])
    (rank : Values Word .int [32768,32768]) : Prop where
  rows : s.regs .nat [32768] "r4_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [32768] "r4_lane"=some (fun i=>i.1.val)
  values : s.regs .bool [1, 32768] "r4_row_values"=some values
  rank : s.regs .int [32768,32768] "r4_rank"=some rank

def rank4Ready (s : State Word) : Prop :=
  ∃ values rank, Rank4Ready s values rank

def rank4Start (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (profile rest) blockCandidate40 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate40,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  rfl

theorem rank4StartReady (rest : Algebra Word) (s : State Word) :
    rank4Ready (rank4Start rest s).val := by
  let t := (rank4Start rest s).val
  have row : ∃ v : Values Word .bool [1, 32768], t.regs .bool [1, 32768] "r4_row_values"=some v := by
    simp [t,rank4Start,State.setReg]
  have column : t.regs .nat [32768] "r4_lane"=some (fun i=>i.1.val) := by
    simp [t,rank4Start,State.setReg]
  have line : t.regs .nat [32768] "r4_z"=some (fun i=>i.1.val) := by
    simp [t,rank4Start,State.setReg]
  have rank : t.regs .int [32768,32768] "r4_rank"=some (fun _=>0) := by
    simp [t,rank4Start,State.setReg]
  obtain ⟨values,atValues⟩ := row
  exact ⟨values,_,⟨line,column,atValues,rank⟩⟩

theorem rank4StartSafe (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") :
    Safety.traceSafeList (profile rest) b blockCandidate40 s := by
  simp [blockCandidate40,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile]
  intro i
  have hi := i.isLt
  change i.val%256*128+(i.val/256)%128 < b "candidate_vscatter"
  omega

def rank4Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank4Ready s values rank) :
    {t : State Word // run (profile rest) loopCandidate40
      (s.setReg "r4_other" .nat [] (fun _=>idx))=some t} := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate40,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,hv,hr,hz,hl]
  rfl

theorem rank4StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank4Ready s values rank) :
    rank4Ready (rank4Step rest s idx values rank h).val := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  let t := (rank4Step rest s idx values rank h).val
  have finished : ∃ v : Values Word .int [32768,32768], t.regs .int [32768,32768] "r4_rank"=some v := by
    simp [t,rank4Step,State.setReg,hv,hr,hz,hl]
  obtain ⟨rankOut,atRank⟩ := finished
  refine ⟨values,rankOut,⟨?_,?_,?_,atRank⟩⟩
  all_goals simp [rank4Step,State.setReg,hv,hr,hz,hl]

theorem rank4StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank4Ready s values rank) (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") :
    Safety.traceSafeList (profile rest) b loopCandidate40
      (s.setReg "r4_other" .nat [] (fun _=>idx)) := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  simp [loopCandidate40,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,profile,hv,hr,hz,hl]
  change idx%256*128+(idx/256)%128 < b "candidate_vscatter"
  omega

attribute [local irreducible] rank4Step in
theorem rank4Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (cap : 32768≤b "candidate_vscatter") (ready : rank4Ready s) :
    ∃ out, Trace (profile rest) b [.forRangeDyn "r4_other" (.constNat 0) (.constNat 32768)
      (.constNat 1) loopCandidate40] s out ∧ rank4Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ (rank4Ready) _ s ready
  intro i t _ next
  obtain ⟨value,rank,proof⟩ := next
  let out := rank4Step rest t i value rank proof
  have frame : out.val.mem=t.mem := by unfold out rank4Step; rfl
  exact ⟨out.val,⟨out.property,rank4StepSafe rest t i value rank proof b cap⟩,
    rank4StepReady rest t i value rank proof,frame⟩

#axiomsClean rank4StartReady
#axiomsClean rank4StartSafe
#axiomsClean rank4StepReady
#axiomsClean rank4StepSafe
#axiomsClean rank4Loop
end
end VeriTile.Triton.FP.PermutePair

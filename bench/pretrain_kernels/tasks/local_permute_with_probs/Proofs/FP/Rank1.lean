import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

structure Rank1Ready (s : State Word) (values : Values Word .real [1536, 128])
    (rank : Values Word .int [1536,128]) : Prop where
  rows : s.regs .nat [1536] "r1_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [128] "r1_lane"=some (fun i=>i.1.val)
  values : s.regs .real [1536, 128] "r1_row_values"=some values
  rank : s.regs .int [1536,128] "r1_rank"=some rank

def rank1Ready (s : State Word) : Prop :=
  ∃ values rank, Rank1Ready s values rank

def rank1Start (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate10 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate10,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem rank1StartReady (rest : Algebra Word) (s : State Word) :
    rank1Ready (rank1Start rest s).val := by
  let t := (rank1Start rest s).val
  have row : ∃ v : Values Word .real [1536, 128], t.regs .real [1536, 128] "r1_row_values"=some v := by
    simp [t,rank1Start,State.setReg]
  have column : t.regs .nat [128] "r1_lane"=some (fun i=>i.1.val) := by
    simp [t,rank1Start,State.setReg]
  have line : t.regs .nat [1536] "r1_z"=some (fun i=>i.1.val) := by
    simp [t,rank1Start,State.setReg]
  have rank : t.regs .int [1536,128] "r1_rank"=some (fun _=>0) := by
    simp [t,rank1Start,State.setReg]
  obtain ⟨values,atValues⟩ := row
  exact ⟨values,_,⟨line,column,atValues,rank⟩⟩

theorem rank1StartSafe (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "parameter0") :
    Safety.traceSafeList (model rest) b blockCandidate10 s := by
  simp [blockCandidate10,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  change i.val/6%256*128+j.val%128 < b "parameter0"
  omega

def rank1Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .real [1536, 128]) (rank : Values Word .int [1536,128])
    (h : Rank1Ready s values rank) :
    {t : State Word // run (model rest) loopCandidate10
      (s.setReg "r1_other" .nat [] (fun _=>idx))=some t} := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate10,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,hv,hr,hz,hl]
  rfl

theorem rank1StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .real [1536, 128]) (rank : Values Word .int [1536,128])
    (h : Rank1Ready s values rank) :
    rank1Ready (rank1Step rest s idx values rank h).val := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  let t := (rank1Step rest s idx values rank h).val
  have finished : ∃ v : Values Word .int [1536,128], t.regs .int [1536,128] "r1_rank"=some v := by
    simp [t,rank1Step,State.setReg,hv,hr,hz,hl]
  obtain ⟨rankOut,atRank⟩ := finished
  refine ⟨values,rankOut,⟨?_,?_,?_,atRank⟩⟩
  all_goals simp [rank1Step,State.setReg,hv,hr,hz,hl]

theorem rank1StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .real [1536, 128]) (rank : Values Word .int [1536,128])
    (h : Rank1Ready s values rank) (b : RegionName→Nat) (cap : 32768≤b "parameter0") :
    Safety.traceSafeList (model rest) b loopCandidate10
      (s.setReg "r1_other" .nat [] (fun _=>idx)) := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  simp [loopCandidate10,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,hv,hr,hz,hl]
  intro i
  have hi := i.isLt
  change i.val/6%256*128+idx%128 < b "parameter0"
  omega

attribute [local irreducible] rank1Step in
theorem rank1Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (cap : 32768≤b "parameter0") (ready : rank1Ready s) :
    ∃ out, Trace (model rest) b [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate10] s out ∧ rank1Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ (rank1Ready) _ s ready
  intro i t _ next
  obtain ⟨value,rank,proof⟩ := next
  let out := rank1Step rest t i value rank proof
  have frame : out.val.mem=t.mem := by unfold out rank1Step; rfl
  exact ⟨out.val,⟨out.property,rank1StepSafe rest t i value rank proof b cap⟩,
    rank1StepReady rest t i value rank proof,frame⟩

#axiomsClean rank1StartReady
#axiomsClean rank1StartSafe
#axiomsClean rank1StepReady
#axiomsClean rank1StepSafe
#axiomsClean rank1Loop
end
end VeriTile.Triton.FP.PermuteProbabilityPair

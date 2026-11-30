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

structure Rank8Ready (s : State Word) (values : Values Word .bool [1, 32768])
    (rank : Values Word .int [32768,32768]) : Prop where
  rows : s.regs .nat [32768] "r8_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [32768] "r8_lane"=some (fun i=>i.1.val)
  values : s.regs .bool [1, 32768] "r8_row_values"=some values
  rank : s.regs .int [32768,32768] "r8_rank"=some rank

def rank8Ready (s : State Word) : Prop :=
  ∃ values rank, Rank8Ready s values rank

def rank8Start (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockCandidate80 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate80,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem rank8StartReady (rest : Algebra Word) (s : State Word) :
    rank8Ready (rank8Start rest s).val := by
  let t := (rank8Start rest s).val
  have row : ∃ v : Values Word .bool [1, 32768], t.regs .bool [1, 32768] "r8_row_values"=some v := by
    simp [t,rank8Start,State.setReg]
  have column : t.regs .nat [32768] "r8_lane"=some (fun i=>i.1.val) := by
    simp [t,rank8Start,State.setReg]
  have line : t.regs .nat [32768] "r8_z"=some (fun i=>i.1.val) := by
    simp [t,rank8Start,State.setReg]
  have rank : t.regs .int [32768,32768] "r8_rank"=some (fun _=>0) := by
    simp [t,rank8Start,State.setReg]
  obtain ⟨values,atValues⟩ := row
  exact ⟨values,_,⟨line,column,atValues,rank⟩⟩

theorem rank8StartSafe (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") :
    Safety.traceSafeList (model rest) b blockCandidate80 s := by
  simp [blockCandidate80,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  intro i
  have hi := i.isLt
  change i.val%256*128+(i.val/256)%128 < b "candidate_vscatter"
  omega

def rank8Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank8Ready s values rank) :
    {t : State Word // run (model rest) loopCandidate80
      (s.setReg "r8_other" .nat [] (fun _=>idx))=some t} := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate80,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,hv,hr,hz,hl]
  rfl

theorem rank8StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank8Ready s values rank) :
    rank8Ready (rank8Step rest s idx values rank h).val := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  let t := (rank8Step rest s idx values rank h).val
  have finished : ∃ v : Values Word .int [32768,32768], t.regs .int [32768,32768] "r8_rank"=some v := by
    simp [t,rank8Step,State.setReg,hv,hr,hz,hl]
  obtain ⟨rankOut,atRank⟩ := finished
  refine ⟨values,rankOut,⟨?_,?_,?_,atRank⟩⟩
  all_goals simp [rank8Step,State.setReg,hv,hr,hz,hl]

theorem rank8StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .bool [1, 32768]) (rank : Values Word .int [32768,32768])
    (h : Rank8Ready s values rank) (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") :
    Safety.traceSafeList (model rest) b loopCandidate80
      (s.setReg "r8_other" .nat [] (fun _=>idx)) := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  simp [loopCandidate80,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,hv,hr,hz,hl]
  change idx%256*128+(idx/256)%128 < b "candidate_vscatter"
  omega

attribute [local irreducible] rank8Step in
theorem rank8Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (cap : 32768≤b "candidate_vscatter") (ready : rank8Ready s) :
    ∃ out, Trace (model rest) b [.forRangeDyn "r8_other" (.constNat 0) (.constNat 32768)
      (.constNat 1) loopCandidate80] s out ∧ rank8Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ (rank8Ready) _ s ready
  intro i t _ next
  obtain ⟨value,rank,proof⟩ := next
  let out := rank8Step rest t i value rank proof
  have frame : out.val.mem=t.mem := by unfold out rank8Step; rfl
  exact ⟨out.val,⟨out.property,rank8StepSafe rest t i value rank proof b cap⟩,
    rank8StepReady rest t i value rank proof,frame⟩

#axiomsClean rank8StartReady
#axiomsClean rank8StartSafe
#axiomsClean rank8StepReady
#axiomsClean rank8StepSafe
#axiomsClean rank8Loop
end
end VeriTile.Triton.FP.PermuteProbabilityPair

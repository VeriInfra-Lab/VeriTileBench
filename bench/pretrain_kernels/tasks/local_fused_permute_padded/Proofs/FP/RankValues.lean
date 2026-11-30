import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Loop

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedPermutePair (model)
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

structure Rank0Ready (s : State Word) (values : Values Word .real [256, 128])
    (rank : Values Word .int [256,128]) : Prop where
  rows : s.regs .nat [256] "r0_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [128] "r0_lane"=some (fun i=>i.1.val)
  values : s.regs .real [256, 128] "r0_row_values"=some values
  rank : s.regs .int [256,128] "r0_rank"=some rank

def rank0Ready (s : State Word) : Prop :=
  ∃ values rank, Rank0Ready s values rank

def rank0Start (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) blockOriginal00 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal00,stageOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  rfl

theorem rank0StartReady (rest : Algebra Word) (s : State Word) :
    rank0Ready (rank0Start rest s).val := by
  let t := (rank0Start rest s).val
  have row : ∃ v : Values Word .real [256, 128], t.regs .real [256, 128] "r0_row_values"=some v := by
    simp [t,rank0Start,State.setReg]
  have column : t.regs .nat [128] "r0_lane"=some (fun i=>i.1.val) := by
    simp [t,rank0Start,State.setReg]
  have line : t.regs .nat [256] "r0_z"=some (fun i=>i.1.val) := by
    simp [t,rank0Start,State.setReg]
  have rank : t.regs .int [256,128] "r0_rank"=some (fun _=>0) := by
    simp [t,rank0Start,State.setReg]
  obtain ⟨values,atValues⟩ := row
  exact ⟨values,_,⟨line,column,atValues,rank⟩⟩

theorem rank0StartSafe (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "parameter0") :
    Safety.traceSafeList (model rest) b blockOriginal00 s := by
  simp [blockOriginal00,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile]
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  change i.val*128+j.val%128 < b "parameter0"
  omega

def rank0Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .real [256, 128]) (rank : Values Word .int [256,128])
    (h : Rank0Ready s values rank) :
    {t : State Word // run (model rest) loopOriginal00
      (s.setReg "r0_other" .nat [] (fun _=>idx))=some t} := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  refine ⟨?_,?_⟩
  swap
  simp [loopOriginal00,stageOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,hv,hr,hz,hl]
  rfl

theorem rank0StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .real [256, 128]) (rank : Values Word .int [256,128])
    (h : Rank0Ready s values rank) :
    rank0Ready (rank0Step rest s idx values rank h).val := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  let t := (rank0Step rest s idx values rank h).val
  have finished : ∃ v : Values Word .int [256,128], t.regs .int [256,128] "r0_rank"=some v := by
    simp [t,rank0Step,State.setReg,hv,hr,hz,hl]
  obtain ⟨rankOut,atRank⟩ := finished
  refine ⟨values,rankOut,⟨?_,?_,?_,atRank⟩⟩
  all_goals simp [rank0Step,State.setReg,hv,hr,hz,hl]

theorem rank0StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (values : Values Word .real [256, 128]) (rank : Values Word .int [256,128])
    (h : Rank0Ready s values rank) (b : RegionName→Nat) (cap : 32768≤b "parameter0") :
    Safety.traceSafeList (model rest) b loopOriginal00
      (s.setReg "r0_other" .nat [] (fun _=>idx)) := by
  have hv := h.values
  have hr := h.rank
  have hz := h.rows
  have hl := h.lanes
  simp [loopOriginal00,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,hv,hr,hz,hl]
  intro i
  have hi := i.isLt
  change i.val*128+idx%128 < b "parameter0"
  omega

attribute [local irreducible] rank0Step in
theorem rank0Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (cap : 32768≤b "parameter0") (ready : rank0Ready s) :
    ∃ out, Trace (model rest) b [.forRangeDyn "r0_other" (.constNat 0) (.constNat 128)
      (.constNat 1) loopOriginal00] s out ∧ rank0Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ (rank0Ready) _ s ready
  intro i t _ next
  obtain ⟨value,rank,proof⟩ := next
  let out := rank0Step rest t i value rank proof
  have frame : out.val.mem=t.mem := by unfold out rank0Step; rfl
  exact ⟨out.val,⟨out.property,rank0StepSafe rest t i value rank proof b cap⟩,
    rank0StepReady rest t i value rank proof,frame⟩

#axiomsClean rank0StartReady
#axiomsClean rank0StartSafe
#axiomsClean rank0StepReady
#axiomsClean rank0StepSafe
#axiomsClean rank0Loop
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Rank0

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

structure Cut0Ready (s : State Word) (selected : Values Word .bool [1536,128])
    (value : Values Word .int [1536]) : Prop where
  rows : s.regs .nat [1536] "r0_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [128] "r0_lane"=some (fun i=>i.1.val)
  selected : s.regs .bool [1536,128] "r0_selected"=some selected
  value : s.regs .int [1536] "r0_value"=some value

def cut0Ready (s : State Word) : Prop := ∃ selected value, Cut0Ready s selected value

def cut0Setup (rest : Algebra Word) (s : State Word)
    (values : Values Word .real [1536, 128]) (ranks : Values Word .int [1536,128])
    (ready : Rank0Ready s values ranks) :
    {t : State Word // run (model rest) blockCandidate01 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate01,stageCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]
  rfl

theorem cut0SetupSafe (rest : Algebra Word) (s : State Word)
    (values : Values Word .real [1536, 128]) (ranks : Values Word .int [1536,128])
    (ready : Rank0Ready s values ranks) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate01 s := by
  simp [blockCandidate01,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]

theorem cut0SetupReady (rest : Algebra Word) (s : State Word)
    (values : Values Word .real [1536, 128]) (ranks : Values Word .int [1536,128])
    (ready : Rank0Ready s values ranks) :
    cut0Ready (cut0Setup rest s values ranks ready).val := by
  let t := (cut0Setup rest s values ranks ready).val
  have select : ∃ v : Values Word .bool [1536,128], t.regs .bool [1536,128] "r0_selected"=some v := by
    simp [t,cut0Setup,State.setReg]
  obtain ⟨selected,e⟩ := select
  refine ⟨selected,fun _=>0,⟨?_,?_,e,?_⟩⟩
  all_goals simp [t,cut0Setup,State.setReg,ready.values,ready.rank,ready.rows,ready.lanes]

def cut0Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut0Ready s selected value) :
    {t : State Word // run (model rest) loopCandidate01
      (s.setReg "r0_cutoff" .nat [] (fun _=>idx))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate01,stageCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  rfl

theorem cut0StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut0Ready s selected value) :
    cut0Ready (cut0Step rest s idx selected value ready).val := by
  let t := (cut0Step rest s idx selected value ready).val
  have updated : ∃ v : Values Word .int [1536], t.regs .int [1536] "r0_value"=some v := by
    simp [t,cut0Step,State.setReg]
  obtain ⟨new,e⟩ := updated
  refine ⟨selected,new,⟨?_,?_,?_,e⟩⟩
  all_goals simp [t,cut0Step,State.setReg,ready.rows,ready.lanes,ready.selected,ready.value]

theorem cut0StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut0Ready s selected value) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b loopCandidate01
      (s.setReg "r0_cutoff" .nat [] (fun _=>idx)) := by
  simp [loopCandidate01,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]

attribute [local irreducible] cut0Step in
theorem cut0Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (ready : cut0Ready s) :
    ∃ out, Trace (model rest) b [.forRangeDyn "r0_cutoff" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate01] s out ∧ cut0Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ cut0Ready _ s ready
  intro i t _ next
  obtain ⟨select,value,proof⟩ := next
  let out := cut0Step rest t i select value proof
  have frame : out.val.mem=t.mem := by unfold out cut0Step; rfl
  exact ⟨out.val,⟨out.property,cut0StepSafe rest t i select value proof b⟩,
    cut0StepReady rest t i select value proof,frame⟩

def publish0Run (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut0Ready s selected value) :
    {t : State Word // run (model rest) blockCandidate02 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate02,stageCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  rfl

theorem publish0Safe (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut0Ready s selected value) (b : RegionName→Nat) (source : 32768≤b "parameter0") (output : 1536≤b "candidate_vtopk_value") :
    Safety.traceSafeList (model rest) b blockCandidate02 s := by
  simp [blockCandidate02,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  constructor
  · intro i
    have hi:=i.isLt
    refine Nat.lt_of_lt_of_le ?_ source
    omega
  · intro i
    exact i.isLt.trans_le output

theorem publish0Frame (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut0Ready s selected value)
    (slot : RegionName) (i : Nat) (outside : slot≠"candidate_vtopk_value" ∨ 1536 ≤ i) :
    (publish0Run rest s selected value ready).val.mem slot i=s.mem slot i := by
  simp only [publish0Run]
  exact DenseRoundtrip.dense_frame 1536 "candidate_vtopk_value" _ _ slot i outside

attribute [local irreducible] rank0Start cut0Setup publish0Run in
theorem executeRank0 (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "parameter0") (output : 1536≤b "candidate_vtopk_value") :
    ∃ out, Trace (model rest) b (stageCandidate0.surfaceBody) s out ∧
      ∀ (slot : RegionName) (i : Nat), slot≠"candidate_vtopk_value" ∨ 1536 ≤ i → out.mem slot i=s.mem slot i := by
  let setup := rank0Start rest s
  have starts : Trace (model rest) b blockCandidate00 s setup.val :=
    ⟨setup.property,rank0StartSafe rest s b cap⟩
  obtain ⟨ranked,rankTrace,⟨values,ranks,ready⟩,rankFrame⟩ := rank0Loop rest setup.val b cap (rank0StartReady rest s)
  let pick := cut0Setup rest ranked values ranks ready
  have picked : Trace (model rest) b blockCandidate01 ranked pick.val :=
    ⟨pick.property,cut0SetupSafe rest ranked values ranks ready b⟩
  obtain ⟨counted,cutTrace,⟨selected,counts,valid⟩,cutFrame⟩ := cut0Loop rest pick.val b
    (cut0SetupReady rest ranked values ranks ready)
  let out := publish0Run rest counted selected counts valid
  have finish : Trace (model rest) b blockCandidate02 counted out.val :=
    ⟨out.property,publish0Safe rest counted selected counts valid b cap output⟩
  have init : setup.val.mem=s.mem := by unfold setup rank0Start; rfl
  have selector : pick.val.mem=ranked.mem := by unfold pick cut0Setup; rfl
  refine ⟨out.val,?_,?_⟩
  · rw [piecesCandidate0,List.append_assoc,List.append_assoc,List.append_assoc]
    exact starts.concat (rankTrace.concat (picked.concat (cutTrace.concat finish)))
  · intro slot i outside
    exact (publish0Frame rest counted selected counts valid slot i outside).trans
      (congrArg (fun mem=>mem slot i) (cutFrame.trans (selector.trans (rankFrame.trans init))))

#axiomsClean executeRank0

end
end VeriTile.Triton.FP.PermuteProbabilityPair

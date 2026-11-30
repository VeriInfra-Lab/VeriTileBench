import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Rank1

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

structure Cut1Ready (s : State Word) (selected : Values Word .bool [1536,128])
    (value : Values Word .int [1536]) : Prop where
  rows : s.regs .nat [1536] "r1_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [128] "r1_lane"=some (fun i=>i.1.val)
  selected : s.regs .bool [1536,128] "r1_selected"=some selected
  value : s.regs .int [1536] "r1_value"=some value

def cut1Ready (s : State Word) : Prop := ∃ selected value, Cut1Ready s selected value

def cut1Setup (rest : Algebra Word) (s : State Word)
    (values : Values Word .real [1536, 128]) (ranks : Values Word .int [1536,128])
    (ready : Rank1Ready s values ranks) :
    {t : State Word // run (model rest) blockCandidate11 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate11,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]
  rfl

theorem cut1SetupSafe (rest : Algebra Word) (s : State Word)
    (values : Values Word .real [1536, 128]) (ranks : Values Word .int [1536,128])
    (ready : Rank1Ready s values ranks) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate11 s := by
  simp [blockCandidate11,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]

theorem cut1SetupReady (rest : Algebra Word) (s : State Word)
    (values : Values Word .real [1536, 128]) (ranks : Values Word .int [1536,128])
    (ready : Rank1Ready s values ranks) :
    cut1Ready (cut1Setup rest s values ranks ready).val := by
  let t := (cut1Setup rest s values ranks ready).val
  have select : ∃ v : Values Word .bool [1536,128], t.regs .bool [1536,128] "r1_selected"=some v := by
    simp [t,cut1Setup,State.setReg]
  obtain ⟨selected,e⟩ := select
  refine ⟨selected,fun _=>0,⟨?_,?_,e,?_⟩⟩
  all_goals simp [t,cut1Setup,State.setReg,ready.values,ready.rank,ready.rows,ready.lanes]

def cut1Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut1Ready s selected value) :
    {t : State Word // run (model rest) loopCandidate11
      (s.setReg "r1_cutoff" .nat [] (fun _=>idx))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate11,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  rfl

theorem cut1StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut1Ready s selected value) :
    cut1Ready (cut1Step rest s idx selected value ready).val := by
  let t := (cut1Step rest s idx selected value ready).val
  have updated : ∃ v : Values Word .int [1536], t.regs .int [1536] "r1_value"=some v := by
    simp [t,cut1Step,State.setReg]
  obtain ⟨new,e⟩ := updated
  refine ⟨selected,new,⟨?_,?_,?_,e⟩⟩
  all_goals simp [t,cut1Step,State.setReg,ready.rows,ready.lanes,ready.selected,ready.value]

theorem cut1StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut1Ready s selected value) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b loopCandidate11
      (s.setReg "r1_cutoff" .nat [] (fun _=>idx)) := by
  simp [loopCandidate11,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]

attribute [local irreducible] cut1Step in
theorem cut1Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (ready : cut1Ready s) :
    ∃ out, Trace (model rest) b [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate11] s out ∧ cut1Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ cut1Ready _ s ready
  intro i t _ next
  obtain ⟨select,value,proof⟩ := next
  let out := cut1Step rest t i select value proof
  have frame : out.val.mem=t.mem := by unfold out cut1Step; rfl
  exact ⟨out.val,⟨out.property,cut1StepSafe rest t i select value proof b⟩,
    cut1StepReady rest t i select value proof,frame⟩

def publish1Run (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut1Ready s selected value) :
    {t : State Word // run (model rest) blockCandidate12 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate12,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  rfl

theorem publish1Safe (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut1Ready s selected value) (b : RegionName→Nat) (output : 1536≤b "candidate_vtopk_index") :
    Safety.traceSafeList (model rest) b blockCandidate12 s := by
  simp [blockCandidate12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem publish1Frame (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [1536,128]) (value : Values Word .int [1536])
    (ready : Cut1Ready s selected value)
    (slot : RegionName) (i : Nat) (outside : slot≠"candidate_vtopk_index" ∨ 1536 ≤ i) :
    (publish1Run rest s selected value ready).val.mem slot i=s.mem slot i := by
  simp only [publish1Run]
  exact DenseRoundtrip.dense_frame 1536 "candidate_vtopk_index" _ _ slot i outside

attribute [local irreducible] rank1Start cut1Setup publish1Run in
theorem executeRank1 (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "parameter0") (output : 1536≤b "candidate_vtopk_index") :
    ∃ out, Trace (model rest) b (stageCandidate1.surfaceBody) s out ∧
      ∀ (slot : RegionName) (i : Nat), slot≠"candidate_vtopk_index" ∨ 1536 ≤ i → out.mem slot i=s.mem slot i := by
  let setup := rank1Start rest s
  have starts : Trace (model rest) b blockCandidate10 s setup.val :=
    ⟨setup.property,rank1StartSafe rest s b cap⟩
  obtain ⟨ranked,rankTrace,⟨values,ranks,ready⟩,rankFrame⟩ := rank1Loop rest setup.val b cap (rank1StartReady rest s)
  let pick := cut1Setup rest ranked values ranks ready
  have picked : Trace (model rest) b blockCandidate11 ranked pick.val :=
    ⟨pick.property,cut1SetupSafe rest ranked values ranks ready b⟩
  obtain ⟨counted,cutTrace,⟨selected,counts,valid⟩,cutFrame⟩ := cut1Loop rest pick.val b
    (cut1SetupReady rest ranked values ranks ready)
  let out := publish1Run rest counted selected counts valid
  have finish : Trace (model rest) b blockCandidate12 counted out.val :=
    ⟨out.property,publish1Safe rest counted selected counts valid b output⟩
  have init : setup.val.mem=s.mem := by unfold setup rank1Start; rfl
  have selector : pick.val.mem=ranked.mem := by unfold pick cut1Setup; rfl
  refine ⟨out.val,?_,?_⟩
  · rw [piecesCandidate1,List.append_assoc,List.append_assoc,List.append_assoc]
    exact starts.concat (rankTrace.concat (picked.concat (cutTrace.concat finish)))
  · intro slot i outside
    exact (publish1Frame rest counted selected counts valid slot i outside).trans
      (congrArg (fun mem=>mem slot i) (cutFrame.trans (selector.trans (rankFrame.trans init))))

#axiomsClean executeRank1

end
end VeriTile.Triton.FP.PermuteProbabilityPair

import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Rank8

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

structure Cut8Ready (s : State Word) (selected : Values Word .bool [32768,32768])
    (value : Values Word .int [32768]) : Prop where
  rows : s.regs .nat [32768] "r8_z"=some (fun i=>i.1.val)
  lanes : s.regs .nat [32768] "r8_lane"=some (fun i=>i.1.val)
  selected : s.regs .bool [32768,32768] "r8_selected"=some selected
  value : s.regs .int [32768] "r8_value"=some value

def cut8Ready (s : State Word) : Prop := ∃ selected value, Cut8Ready s selected value

def cut8Setup (rest : Algebra Word) (s : State Word)
    (values : Values Word .bool [1, 32768]) (ranks : Values Word .int [32768,32768])
    (ready : Rank8Ready s values ranks) :
    {t : State Word // run (model rest) blockCandidate81 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate81,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]
  rfl

theorem cut8SetupSafe (rest : Algebra Word) (s : State Word)
    (values : Values Word .bool [1, 32768]) (ranks : Values Word .int [32768,32768])
    (ready : Rank8Ready s values ranks) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b blockCandidate81 s := by
  simp [blockCandidate81,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.values,ready.rank,ready.rows,ready.lanes]

theorem cut8SetupReady (rest : Algebra Word) (s : State Word)
    (values : Values Word .bool [1, 32768]) (ranks : Values Word .int [32768,32768])
    (ready : Rank8Ready s values ranks) :
    cut8Ready (cut8Setup rest s values ranks ready).val := by
  let t := (cut8Setup rest s values ranks ready).val
  have select : ∃ v : Values Word .bool [32768,32768], t.regs .bool [32768,32768] "r8_selected"=some v := by
    simp [t,cut8Setup,State.setReg]
  obtain ⟨selected,e⟩ := select
  refine ⟨selected,fun _=>0,⟨?_,?_,e,?_⟩⟩
  all_goals simp [t,cut8Setup,State.setReg,ready.values,ready.rank,ready.rows,ready.lanes]

def cut8Step (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [32768,32768]) (value : Values Word .int [32768])
    (ready : Cut8Ready s selected value) :
    {t : State Word // run (model rest) loopCandidate81
      (s.setReg "r8_cutoff" .nat [] (fun _=>idx))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [loopCandidate81,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  rfl

theorem cut8StepReady (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [32768,32768]) (value : Values Word .int [32768])
    (ready : Cut8Ready s selected value) :
    cut8Ready (cut8Step rest s idx selected value ready).val := by
  let t := (cut8Step rest s idx selected value ready).val
  have updated : ∃ v : Values Word .int [32768], t.regs .int [32768] "r8_value"=some v := by
    simp [t,cut8Step,State.setReg]
  obtain ⟨new,e⟩ := updated
  refine ⟨selected,new,⟨?_,?_,?_,e⟩⟩
  all_goals simp [t,cut8Step,State.setReg,ready.rows,ready.lanes,ready.selected,ready.value]

theorem cut8StepSafe (rest : Algebra Word) (s : State Word) (idx : Nat)
    (selected : Values Word .bool [32768,32768]) (value : Values Word .int [32768])
    (ready : Cut8Ready s selected value) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b loopCandidate81
      (s.setReg "r8_cutoff" .nat [] (fun _=>idx)) := by
  simp [loopCandidate81,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]

attribute [local irreducible] cut8Step in
theorem cut8Loop (rest : Algebra Word) (s : State Word) (b : RegionName→Nat)
    (ready : cut8Ready s) :
    ∃ out, Trace (model rest) b [.forRangeDyn "r8_cutoff" (.constNat 0) (.constNat 32768)
      (.constNat 1) loopCandidate81] s out ∧ cut8Ready out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ cut8Ready _ s ready
  intro i t _ next
  obtain ⟨select,value,proof⟩ := next
  let out := cut8Step rest t i select value proof
  have frame : out.val.mem=t.mem := by unfold out cut8Step; rfl
  exact ⟨out.val,⟨out.property,cut8StepSafe rest t i select value proof b⟩,
    cut8StepReady rest t i select value proof,frame⟩

def publish8Run (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [32768,32768]) (value : Values Word .int [32768])
    (ready : Cut8Ready s selected value) :
    {t : State Word // run (model rest) blockCandidate82 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockCandidate82,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  rfl

theorem publish8Safe (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [32768,32768]) (value : Values Word .int [32768])
    (ready : Cut8Ready s selected value) (b : RegionName→Nat) (output : 32768≤b "candidate_vsort_index") :
    Safety.traceSafeList (model rest) b blockCandidate82 s := by
  simp [blockCandidate82,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem publish8Frame (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [32768,32768]) (value : Values Word .int [32768])
    (ready : Cut8Ready s selected value)
    (slot : RegionName) (i : Nat) (outside : slot≠"candidate_vsort_index" ∨ 32768 ≤ i) :
    (publish8Run rest s selected value ready).val.mem slot i=s.mem slot i := by
  simp only [publish8Run]
  exact DenseRoundtrip.dense_frame 32768 "candidate_vsort_index" _ _ slot i outside

attribute [local irreducible] rank8Start cut8Setup publish8Run in
theorem executeRank8 (rest : Algebra Word) (s : State Word)
    (b : RegionName→Nat) (cap : 32768≤b "candidate_vscatter") (output : 32768≤b "candidate_vsort_index") :
    ∃ out, Trace (model rest) b (stageCandidate8.surfaceBody) s out ∧
      ∀ (slot : RegionName) (i : Nat), slot≠"candidate_vsort_index" ∨ 32768 ≤ i → out.mem slot i=s.mem slot i := by
  let setup := rank8Start rest s
  have starts : Trace (model rest) b blockCandidate80 s setup.val :=
    ⟨setup.property,rank8StartSafe rest s b cap⟩
  obtain ⟨ranked,rankTrace,⟨values,ranks,ready⟩,rankFrame⟩ := rank8Loop rest setup.val b cap (rank8StartReady rest s)
  let pick := cut8Setup rest ranked values ranks ready
  have picked : Trace (model rest) b blockCandidate81 ranked pick.val :=
    ⟨pick.property,cut8SetupSafe rest ranked values ranks ready b⟩
  obtain ⟨counted,cutTrace,⟨selected,counts,valid⟩,cutFrame⟩ := cut8Loop rest pick.val b
    (cut8SetupReady rest ranked values ranks ready)
  let out := publish8Run rest counted selected counts valid
  have finish : Trace (model rest) b blockCandidate82 counted out.val :=
    ⟨out.property,publish8Safe rest counted selected counts valid b output⟩
  have init : setup.val.mem=s.mem := by unfold setup rank8Start; rfl
  have selector : pick.val.mem=ranked.mem := by unfold pick cut8Setup; rfl
  refine ⟨out.val,?_,?_⟩
  · rw [piecesCandidate8,List.append_assoc,List.append_assoc,List.append_assoc]
    exact starts.concat (rankTrace.concat (picked.concat (cutTrace.concat finish)))
  · intro slot i outside
    exact (publish8Frame rest counted selected counts valid slot i outside).trans
      (congrArg (fun mem=>mem slot i) (cutFrame.trans (selector.trans (rankFrame.trans init))))

#axiomsClean executeRank8

end
end VeriTile.Triton.FP.PermuteProbabilityPair

import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.RankIndex

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange List.foldl TileShape.allIndices

def chooseFirst (i : TileIndex [256,128]) : Bool := decide (i.2.1.val=0)

def CountsZero (s : State Word) := Cut1Ready s chooseFirst (fun _=>0)

theorem choose_first (rest : Algebra Word) (s : State Word) (ready : RankAt 128 s) :
    CountsZero (cut1Setup rest s _ _ ready.2).val := by
  have facts := ready.2
  refine ⟨?_,?_,?_,?_⟩
  · simp [cut1Setup,State.setReg,facts.rows]
  · simp [cut1Setup,State.setReg,facts.lanes]
  · simp [cut1Setup,State.setReg]
    funext i
    have fit : i.2.1.val≤128 := Nat.le_of_lt i.2.1.isLt
    simp [chooseFirst,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,numericEq,fit]
  · simp [cut1Setup,State.setReg]

theorem cutoff_zero (rest : Algebra Word) (s : State Word) (cursor : Nat) (ready : CountsZero s) :
    CountsZero (cut1Step rest s cursor _ _ ready).val := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [cut1Step,State.setReg,ready.rows]
  · simp [cut1Step,State.setReg,ready.lanes]
  · simp [cut1Step,State.setReg,ready.selected]
  · simp [cut1Step,State.setReg]
    funext i
    simp [chooseFirst,TileShape.discreteBoolSum,TileShape.boolCount32,TileShape.insertAxisIndex,bop,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,natLt]
    have count_zero {n : Nat} (lanes : Finset (Fin n)) (absent : ∀ j ∈ lanes, False) :
        (4294967296 : Int) ∣ (lanes.card : Int) := by
      have empty := Finset.eq_empty_iff_forall_notMem.mpr absent
      simp [empty]
    apply count_zero
    intro j member
    simp only [Finset.mem_filter] at member
    obtain ⟨_, atZero, beyond⟩ := member
    subst j
    exact Nat.not_lt_zero _ beyond

attribute [local irreducible] cut1Step in
theorem cutoff_loop_zero (rest : Algebra Word) (s : State Word) (b : RegionName→Nat) (ready : CountsZero s) :
    ∃ out, Trace (model rest) b [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128)
      (.constNat 1) loopCandidate11] s out ∧ CountsZero out ∧ out.mem=s.mem := by
  apply verifiedLoopStmt _ _ _ _ _ CountsZero _ s ready
  intro i t _ next
  let out := cut1Step rest t i _ _ next
  exact ⟨out.val,⟨out.property,cut1StepSafe rest t i _ _ next b⟩,cutoff_zero rest t i next,
    by unfold out cut1Step; rfl⟩

def publishOriginalIndicesRun (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [256,128]) (value : Values Word .int [256])
    (ready : Cut1Ready s selected value) :
    {t : State Word // run (model rest) blockOriginal12 s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [blockOriginal12,stageOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  rfl

theorem publishOriginalIndicesSafe (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [256,128]) (value : Values Word .int [256])
    (ready : Cut1Ready s selected value) (b : RegionName→Nat) (output : 256≤b "vtopk_index") :
    Safety.traceSafeList (model rest) b blockOriginal12 s := by
  simp [blockOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,stageOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,model,VeriTile.Triton.FP.PermutePair.profile,ready.rows,ready.lanes,ready.selected,ready.value]
  intro i
  exact i.isLt.trans_le output

theorem publishOriginalIndicesFrame (rest : Algebra Word) (s : State Word)
    (selected : Values Word .bool [256,128]) (value : Values Word .int [256])
    (ready : Cut1Ready s selected value)
    (slot : RegionName) (i : Nat) (outside : slot≠"vtopk_index" ∨ 256 ≤ i) :
    (publishOriginalIndicesRun rest s selected value ready).val.mem slot i=s.mem slot i := by
  simp only [publishOriginalIndicesRun]
  exact DenseRoundtrip.dense_frame 256 "vtopk_index" _ _ slot i outside

#axiomsClean choose_first
#axiomsClean cutoff_loop_zero
end
end VeriTile.Triton.FP.FusedPermutePaddedPair

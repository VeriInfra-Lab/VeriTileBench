import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortRank
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortIteration

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort
open VeriTile.Triton.FP.StableTopKScratch (Trace readIndex)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def prepareCut (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady (rankRegisters stem) d s values ranks) :
    {t : State α // run M (cutSetupCode stem) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [rankRegisters] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [cutSetupCode,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,reg_eq_iff,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem prepare_cut_ready (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady (rankRegisters stem) d s values ranks) :
    CutReady (rankRegisters stem) (cutRegisters stem) (prepareCut stem M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [rankRegisters] at hz hl
  constructor <;> simp [prepareCut,rankRegisters,cutRegisters,State.setReg,reg_eq_iff,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem prepare_cut_safe (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady (rankRegisters stem) d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (cutSetupCode stem) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [rankRegisters] at hz hRank
  simp [cutSetupCode,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,reg_eq_iff,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem prepare_cut_memory (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady (rankRegisters stem) d s values ranks) :
    (prepareCut stem M d s values ranks ready).val.mem=s.mem := rfl

def advanceCutState (stem : String) {α : Type} [Inhabited α] (M : Algebra α)
    (d : Regions) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady (rankRegisters stem) (cutRegisters stem) s chosen acc) :
    {t : State α // run M (cutStepCode stem)
       (s.setReg (cutRegisters stem).cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [rankRegisters,cutRegisters] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [cutStepCode,cutRegisters,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,reg_eq_iff,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem advance_cut_ready (stem : String) {α : Type} [Inhabited α] (M : Algebra α)
    (d : Regions) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady (rankRegisters stem) (cutRegisters stem) s chosen acc) :
    CutReady (rankRegisters stem) (cutRegisters stem) (advanceCutState stem M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [rankRegisters,cutRegisters] at hz hl hsel hc
  constructor <;>
    simp [advanceCutState,rankRegisters,cutRegisters,State.setReg,reg_eq_iff,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem advance_cut_safe (stem : String) {α : Type} [Inhabited α] (M : Algebra α)
    (d : Regions) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady (rankRegisters stem) (cutRegisters stem) s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (cutStepCode stem)
      (s.setReg (cutRegisters stem).cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [rankRegisters,cutRegisters] at hl hsel hc
  simp [cutStepCode,cutRegisters,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,reg_eq_iff,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem advance_cut_memory (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady (rankRegisters stem) (cutRegisters stem) s chosen acc) :
    (advanceCutState stem M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean prepare_cut_ready
#axiomsClean prepare_cut_safe
#axiomsClean advance_cut_ready
#axiomsClean advance_cut_safe

theorem executeCut (stem : String) {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Regions) (s : State α)
    (b : RegionName→Nat) (bound : 512≤b d.clean) (vals : Clean α)
    (read : ∀ i : Fin 512, (s.mem d.clean i.val).read .real=vals i) :
    let chosen := selectedRanks (computeRank eq lt vals 16)
    ∃ t, Trace (rankModel rest eq lt) b (sortCommon stem d) s t ∧
      CutReady (rankRegisters stem) (cutRegisters stem) t chosen (computeCut chosen 16) ∧ t.mem=s.mem := by
  let M := rankModel rest eq lt
  let ranks := computeRank eq lt vals 16
  let chosen := selectedRanks ranks
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := executeRank stem rest eq lt d s b bound vals read
  let setup := prepareCut stem M d ranked vals ranks rankReady
  have ready : CutReady (rankRegisters stem) (cutRegisters stem) setup.val chosen (computeCut chosen 0) :=
    prepare_cut_ready stem M d ranked vals ranks rankReady
  have next (cur : Nat) (z : State α) (_ : cur<16)
      (ok : CutReady (rankRegisters stem) (cutRegisters stem) z chosen (computeCut chosen cur)) :
      ∃ t, run M (cutStepCode stem) (z.setReg (cutRegisters stem).cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (cutStepCode stem) (z.setReg (cutRegisters stem).cutoff .nat [] (fun _=>cur)) ∧
        CutReady (rankRegisters stem) (cutRegisters stem) t chosen (computeCut chosen (cur+1)) ∧ t.mem=z.mem := by
    let out := advanceCutState stem M d z chosen (computeCut chosen cur) cur ok
    refine ⟨out.val,out.property,advance_cut_safe stem M d z chosen _ cur ok b,?_,rfl⟩
    rw [cut_succ]
    exact advance_cut_ready stem M d z chosen _ cur ok
  obtain ⟨t,ran,safe,reg,mem⟩ := cut_loop M b (rankRegisters stem) (cutRegisters stem) (cutStepCode stem)
    chosen 16 next 0 (by decide) setup.val ready
  have setupTrace : Trace M b (cutSetupCode stem) ranked setup.val :=
    ⟨setup.property, prepare_cut_safe stem M d ranked vals ranks rankReady b⟩
  have loopTrace : Trace M b [cutLoop stem] setup.val t := Trace.rangeStmt ran safe
  have combined := rankTrace.concat (setupTrace.concat loopTrace)
  refine ⟨t, ?_, reg, ?_⟩
  · simpa only [sortCommon, List.append_assoc] using combined
  · exact mem.trans ((prepare_cut_memory stem M d ranked vals ranks rankReady).trans rankMem)


#axiomsClean executeCut

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution

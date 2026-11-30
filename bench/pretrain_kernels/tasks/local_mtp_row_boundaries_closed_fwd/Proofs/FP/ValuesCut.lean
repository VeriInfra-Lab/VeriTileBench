import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ValuesRank
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.CutBase

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum


def valuesCutHead (n : Nat) := (valuesAfterRank n).take 2
def valuesCutLoop (n : Nat) :=
  match ((valuesAfterRank n).drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _=>[]
def valuesCutTail (n : Nat) := (valuesAfterRank n).drop 3

def valuesCutProgram (n : Nat) :=
  valuesCutHead n ++ [.forRangeDyn valuesNames.cutoff (.constNat 0) (.constNat 127) (.constNat 1) (valuesCutLoop n)]

theorem values_cut_split (n : Nat) : valuesAfterRank n=valuesCutProgram n++valuesCutTail n := rfl

def valuesCutSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n valuesNames s flags 127) :
    {t : State α // run M (valuesCutHead n) s=some t} := by
  have hz := h.row
  have hr := h.rank
  dsimp [valuesNames] at hz hr
  refine ⟨?_,?_⟩
  swap
  simp [valuesCutHead,valuesAfterRank,originalSortValuesWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hz,hr]
  rfl

theorem values_cut_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n valuesNames s flags 127) (b : RegionName→Nat) :
    Safety.traceSafeList M b (valuesCutHead n) s := by
  have hz := h.row
  have hr := h.rank
  dsimp [valuesNames] at hz hr
  simp [valuesCutHead,valuesAfterRank,originalSortValuesWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hz,hr]

theorem values_cut_setup_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n valuesNames s flags 127) :
    CutReady n fits valuesNames (valuesCutSetup n M s flags h).val flags 0 := by
  have hz := h.row
  have hl := h.lane
  dsimp [valuesNames] at hz hl
  constructor
  · simp [valuesCutSetup,valuesNames,State.setReg,hz]
  · simp [valuesCutSetup,valuesNames,State.setReg,hl]
  · simp [valuesCutSetup,valuesNames,State.setReg]
    funext j
    simp [rankValues,rankPrefix_full,selected,bop,TileShape.dropInsertedIndex,Broadcast.leftIndex,Broadcast.rightIndex]
  · simp [valuesCutSetup,valuesNames,State.setReg,cutValues_zero]

def valuesCutStep {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : CutReady n fits valuesNames s flags cur) :
    {t : State α // run M (valuesCutLoop n) (s.setReg valuesNames.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := h.lane
  have hs := h.selected
  have hc := h.count
  dsimp [valuesNames] at hl hs hc
  refine ⟨?_,?_⟩
  swap
  simp [valuesCutLoop,valuesAfterRank,originalSortValuesWidth,valuesNames,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hl,hs,hc]
  rfl

theorem values_cut_step_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : CutReady n fits valuesNames s flags cur) (b : RegionName→Nat) :
    Safety.traceSafeList M b (valuesCutLoop n) (s.setReg valuesNames.cutoff .nat [] (fun _=>cur)) := by
  have hl := h.lane
  have hs := h.selected
  have hc := h.count
  dsimp [valuesNames] at hl hs hc
  simp [valuesCutLoop,valuesAfterRank,originalSortValuesWidth,valuesNames,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hl,hs,hc]

theorem values_cut_step_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : CutReady n fits valuesNames s flags cur) :
    CutReady n fits valuesNames (valuesCutStep n fits M s flags cur h).val flags (cur+1) := by
  have hz := h.row
  have hl := h.lane
  have hs := h.selected
  dsimp [valuesNames] at hz hl hs
  constructor
  · simp [valuesCutStep,valuesNames,State.setReg,hz]
  · simp [valuesCutStep,valuesNames,State.setReg,hl]
  · simp [valuesCutStep,valuesNames,State.setReg,hs]
  · simp [valuesCutStep,valuesNames,State.setReg]
    funext j
    simpa [bop,TileShape.dropInsertedIndex,Broadcast.leftIndex,Broadcast.rightIndex] using
      cut_step_math (α := α) n fits flags cur j

theorem values_cutoffs {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n valuesNames s flags 127) (b : RegionName→Nat) :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (valuesCutProgram n) s t ∧ CutReady n fits valuesNames t flags 127 ∧ t.mem=s.mem := by
  let setup := valuesCutSetup n M s flags h
  have ready : CutReady n fits valuesNames setup.val flags 0 := values_cut_setup_ready n fits M s flags h
  have next (cur : Nat) (z : State α) (_ : cur<127) (ok : CutReady n fits valuesNames z flags cur) :
      ∃ t, run M (valuesCutLoop n) (z.setReg valuesNames.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (valuesCutLoop n) (z.setReg valuesNames.cutoff .nat [] (fun _=>cur)) ∧
        CutReady n fits valuesNames t flags (cur+1) ∧ t.mem=z.mem :=
    ⟨(valuesCutStep n fits M z flags cur ok).val,(valuesCutStep n fits M z flags cur ok).property,
      values_cut_step_safe n fits M z flags cur ok b,values_cut_step_ready n fits M z flags cur ok,rfl⟩
  obtain ⟨t,ran,safe,regs,mem⟩ := run_range M b valuesNames.cutoff (valuesCutLoop n) 127
    (fun cur z=>CutReady n fits valuesNames z flags cur) next 0 (by decide) setup.val ready
  exact ⟨t,VeriTile.Triton.FP.StableTopKScratch.Trace.concat ⟨setup.property,values_cut_setup_safe n M s flags h b⟩ (VeriTile.Triton.FP.StableTopKScratch.Trace.rangeStmt ran safe),regs,mem⟩

#axiomsClean values_cutoffs

end
end VeriTile.Triton.FP.MTPBoundary

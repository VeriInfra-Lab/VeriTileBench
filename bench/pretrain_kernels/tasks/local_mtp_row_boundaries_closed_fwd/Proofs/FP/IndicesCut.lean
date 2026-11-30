import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.IndicesRank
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


def indicesCutHead (n : Nat) := (indicesAfterRank n).take 2
def indicesCutLoop (n : Nat) :=
  match ((indicesAfterRank n).drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _=>[]
def indicesCutTail (n : Nat) := (indicesAfterRank n).drop 3

def indicesCutProgram (n : Nat) :=
  indicesCutHead n ++ [.forRangeDyn indicesNames.cutoff (.constNat 0) (.constNat 127) (.constNat 1) (indicesCutLoop n)]

theorem indices_cut_split (n : Nat) : indicesAfterRank n=indicesCutProgram n++indicesCutTail n := rfl

def indicesCutSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n indicesNames s flags 127) :
    {t : State α // run M (indicesCutHead n) s=some t} := by
  have hz := h.row
  have hr := h.rank
  dsimp [indicesNames] at hz hr
  refine ⟨?_,?_⟩
  swap
  simp [indicesCutHead,indicesAfterRank,originalSortIndicesWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hz,hr]
  rfl

theorem indices_cut_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n indicesNames s flags 127) (b : RegionName→Nat) :
    Safety.traceSafeList M b (indicesCutHead n) s := by
  have hz := h.row
  have hr := h.rank
  dsimp [indicesNames] at hz hr
  simp [indicesCutHead,indicesAfterRank,originalSortIndicesWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hz,hr]

theorem indices_cut_setup_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n indicesNames s flags 127) :
    CutReady n fits indicesNames (indicesCutSetup n M s flags h).val flags 0 := by
  have hz := h.row
  have hl := h.lane
  dsimp [indicesNames] at hz hl
  constructor
  · simp [indicesCutSetup,indicesNames,State.setReg,hz]
  · simp [indicesCutSetup,indicesNames,State.setReg,hl]
  · simp [indicesCutSetup,indicesNames,State.setReg]
    funext j
    simp [rankValues,rankPrefix_full,selected,bop,TileShape.dropInsertedIndex,Broadcast.leftIndex,Broadcast.rightIndex]
  · simp [indicesCutSetup,indicesNames,State.setReg,cutValues_zero]

def indicesCutStep {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : CutReady n fits indicesNames s flags cur) :
    {t : State α // run M (indicesCutLoop n) (s.setReg indicesNames.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := h.lane
  have hs := h.selected
  have hc := h.count
  dsimp [indicesNames] at hl hs hc
  refine ⟨?_,?_⟩
  swap
  simp [indicesCutLoop,indicesAfterRank,originalSortIndicesWidth,indicesNames,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hl,hs,hc]
  rfl

theorem indices_cut_step_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : CutReady n fits indicesNames s flags cur) (b : RegionName→Nat) :
    Safety.traceSafeList M b (indicesCutLoop n) (s.setReg indicesNames.cutoff .nat [] (fun _=>cur)) := by
  have hl := h.lane
  have hs := h.selected
  have hc := h.count
  dsimp [indicesNames] at hl hs hc
  simp [indicesCutLoop,indicesAfterRank,originalSortIndicesWidth,indicesNames,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.dropInsertedIndex,hl,hs,hc]

theorem indices_cut_step_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : CutReady n fits indicesNames s flags cur) :
    CutReady n fits indicesNames (indicesCutStep n fits M s flags cur h).val flags (cur+1) := by
  have hz := h.row
  have hl := h.lane
  have hs := h.selected
  dsimp [indicesNames] at hz hl hs
  constructor
  · simp [indicesCutStep,indicesNames,State.setReg,hz]
  · simp [indicesCutStep,indicesNames,State.setReg,hl]
  · simp [indicesCutStep,indicesNames,State.setReg,hs]
  · simp [indicesCutStep,indicesNames,State.setReg]
    funext j
    simpa [bop,TileShape.dropInsertedIndex,Broadcast.leftIndex,Broadcast.rightIndex] using
      cut_step_math (α := α) n fits flags cur j

theorem indices_cutoffs {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : RankReady n indicesNames s flags 127) (b : RegionName→Nat) :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (indicesCutProgram n) s t ∧ CutReady n fits indicesNames t flags 127 ∧ t.mem=s.mem := by
  let setup := indicesCutSetup n M s flags h
  have ready : CutReady n fits indicesNames setup.val flags 0 := indices_cut_setup_ready n fits M s flags h
  have next (cur : Nat) (z : State α) (_ : cur<127) (ok : CutReady n fits indicesNames z flags cur) :
      ∃ t, run M (indicesCutLoop n) (z.setReg indicesNames.cutoff .nat [] (fun _=>cur))=some t ∧
        Safety.traceSafeList M b (indicesCutLoop n) (z.setReg indicesNames.cutoff .nat [] (fun _=>cur)) ∧
        CutReady n fits indicesNames t flags (cur+1) ∧ t.mem=z.mem :=
    ⟨(indicesCutStep n fits M z flags cur ok).val,(indicesCutStep n fits M z flags cur ok).property,
      indices_cut_step_safe n fits M z flags cur ok b,indices_cut_step_ready n fits M z flags cur ok,rfl⟩
  obtain ⟨t,ran,safe,regs,mem⟩ := run_range M b indicesNames.cutoff (indicesCutLoop n) 127
    (fun cur z=>CutReady n fits indicesNames z flags cur) next 0 (by decide) setup.val ready
  exact ⟨t,VeriTile.Triton.FP.StableTopKScratch.Trace.concat ⟨setup.property,indices_cut_setup_safe n M s flags h b⟩ (VeriTile.Triton.FP.StableTopKScratch.Trace.rangeStmt ran safe),regs,mem⟩

#axiomsClean indices_cutoffs

end
end VeriTile.Triton.FP.MTPBoundary

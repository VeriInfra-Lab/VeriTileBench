import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIndexRank

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def plainIndexCuts : CutNames := ⟨"r5_selected","r5_value","r5_cutoff"⟩

def plainIndexCutStart (d : Scratch) := ((plainSortedIndex d).surfaceBody.drop 5).take 2
def plainIndexCutLoop (d : Scratch) :=
  match ((plainSortedIndex d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def plainIndexCutTail (d : Scratch) := (plainSortedIndex d).surfaceBody.drop 8

theorem plainIndexCut_split (d : Scratch) :
    plainIndexRankAfterRank d=plainIndexCutStart d++
      [.forRangeDyn plainIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (plainIndexCutLoop d)]++
      plainIndexCutTail d := rfl

def plainIndexCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady plainIndexRanks d s values ranks) :
    {t : State α // run M (plainIndexCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [plainIndexRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [plainIndexCutStart,plainSortedIndex,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem plainIndexCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady plainIndexRanks d s values ranks) :
    CutReady plainIndexRanks plainIndexCuts (plainIndexCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [plainIndexRanks] at hz hl
  constructor <;> simp [plainIndexCutSetup,plainIndexRanks,plainIndexCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem plainIndexCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady plainIndexRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (plainIndexCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [plainIndexRanks] at hz hRank
  simp [plainIndexCutStart,plainSortedIndex,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem plainIndexCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady plainIndexRanks d s values ranks) :
    (plainIndexCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def plainIndexCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady plainIndexRanks plainIndexCuts s chosen acc) :
    {t : State α // run M (plainIndexCutLoop d)
       (s.setReg plainIndexCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [plainIndexRanks,plainIndexCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [plainIndexCutLoop,plainSortedIndex,plainIndexCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem plainIndexCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady plainIndexRanks plainIndexCuts s chosen acc) :
    CutReady plainIndexRanks plainIndexCuts (plainIndexCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [plainIndexRanks,plainIndexCuts] at hz hl hsel hc
  constructor <;>
    simp [plainIndexCutStep,plainIndexRanks,plainIndexCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem plainIndexCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady plainIndexRanks plainIndexCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (plainIndexCutLoop d)
      (s.setReg plainIndexCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [plainIndexRanks,plainIndexCuts] at hl hsel hc
  simp [plainIndexCutLoop,plainSortedIndex,plainIndexCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem plainIndexCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady plainIndexRanks plainIndexCuts s chosen acc) :
    (plainIndexCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean plainIndexCut_setup_ready
#axiomsClean plainIndexCut_setup_safe
#axiomsClean plainIndexCut_step_ready
#axiomsClean plainIndexCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

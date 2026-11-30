import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateIndexRank
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def fusedIndexCuts : CutNames := ⟨"r2_selected","r2_value","r2_cutoff"⟩

def fusedIndexCutStart (d : Scratch) := ((fusedSortedIndex d).surfaceBody.drop 5).take 2
def fusedIndexCutLoop (d : Scratch) :=
  match ((fusedSortedIndex d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def fusedIndexCutTail (d : Scratch) := (fusedSortedIndex d).surfaceBody.drop 8

theorem fusedIndexCut_split (d : Scratch) :
    fusedIndexRankAfterRank d=fusedIndexCutStart d++
      [.forRangeDyn fusedIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (fusedIndexCutLoop d)]++
      fusedIndexCutTail d := rfl

def fusedIndexCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedIndexRanks d s values ranks) :
    {t : State α // run M (fusedIndexCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [fusedIndexRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [fusedIndexCutStart,fusedSortedIndex,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem fusedIndexCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedIndexRanks d s values ranks) :
    CutReady fusedIndexRanks fusedIndexCuts (fusedIndexCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [fusedIndexRanks] at hz hl
  constructor <;> simp [fusedIndexCutSetup,fusedIndexRanks,fusedIndexCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem fusedIndexCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedIndexRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (fusedIndexCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [fusedIndexRanks] at hz hRank
  simp [fusedIndexCutStart,fusedSortedIndex,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem fusedIndexCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedIndexRanks d s values ranks) :
    (fusedIndexCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def fusedIndexCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady fusedIndexRanks fusedIndexCuts s chosen acc) :
    {t : State α // run M (fusedIndexCutLoop d)
       (s.setReg fusedIndexCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [fusedIndexRanks,fusedIndexCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [fusedIndexCutLoop,fusedSortedIndex,fusedIndexCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem fusedIndexCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady fusedIndexRanks fusedIndexCuts s chosen acc) :
    CutReady fusedIndexRanks fusedIndexCuts (fusedIndexCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [fusedIndexRanks,fusedIndexCuts] at hz hl hsel hc
  constructor <;>
    simp [fusedIndexCutStep,fusedIndexRanks,fusedIndexCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem fusedIndexCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady fusedIndexRanks fusedIndexCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (fusedIndexCutLoop d)
      (s.setReg fusedIndexCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [fusedIndexRanks,fusedIndexCuts] at hl hsel hc
  simp [fusedIndexCutLoop,fusedSortedIndex,fusedIndexCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem fusedIndexCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady fusedIndexRanks fusedIndexCuts s chosen acc) :
    (fusedIndexCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean fusedIndexCut_setup_ready
#axiomsClean fusedIndexCut_setup_safe
#axiomsClean fusedIndexCut_step_ready
#axiomsClean fusedIndexCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

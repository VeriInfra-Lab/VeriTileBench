import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateValueRank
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

def fusedValueCuts : CutNames := ⟨"r1_selected","r1_value","r1_cutoff"⟩

def fusedValueCutStart (d : Scratch) := ((fusedSortedValue d).surfaceBody.drop 5).take 2
def fusedValueCutLoop (d : Scratch) :=
  match ((fusedSortedValue d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def fusedValueCutTail (d : Scratch) := (fusedSortedValue d).surfaceBody.drop 8

theorem fusedValueCut_split (d : Scratch) :
    fusedValueRankAfterRank d=fusedValueCutStart d++
      [.forRangeDyn fusedValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (fusedValueCutLoop d)]++
      fusedValueCutTail d := rfl

def fusedValueCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedValueRanks d s values ranks) :
    {t : State α // run M (fusedValueCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [fusedValueRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [fusedValueCutStart,fusedSortedValue,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem fusedValueCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedValueRanks d s values ranks) :
    CutReady fusedValueRanks fusedValueCuts (fusedValueCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [fusedValueRanks] at hz hl
  constructor <;> simp [fusedValueCutSetup,fusedValueRanks,fusedValueCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem fusedValueCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedValueRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (fusedValueCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [fusedValueRanks] at hz hRank
  simp [fusedValueCutStart,fusedSortedValue,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem fusedValueCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady fusedValueRanks d s values ranks) :
    (fusedValueCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def fusedValueCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady fusedValueRanks fusedValueCuts s chosen acc) :
    {t : State α // run M (fusedValueCutLoop d)
       (s.setReg fusedValueCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [fusedValueRanks,fusedValueCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [fusedValueCutLoop,fusedSortedValue,fusedValueCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem fusedValueCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady fusedValueRanks fusedValueCuts s chosen acc) :
    CutReady fusedValueRanks fusedValueCuts (fusedValueCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [fusedValueRanks,fusedValueCuts] at hz hl hsel hc
  constructor <;>
    simp [fusedValueCutStep,fusedValueRanks,fusedValueCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem fusedValueCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady fusedValueRanks fusedValueCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (fusedValueCutLoop d)
      (s.setReg fusedValueCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [fusedValueRanks,fusedValueCuts] at hl hsel hc
  simp [fusedValueCutLoop,fusedSortedValue,fusedValueCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem fusedValueCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady fusedValueRanks fusedValueCuts s chosen acc) :
    (fusedValueCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean fusedValueCut_setup_ready
#axiomsClean fusedValueCut_setup_safe
#axiomsClean fusedValueCut_step_ready
#axiomsClean fusedValueCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedValueRank

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def biasedValueCuts : CutNames := ⟨"r5_selected","r5_value","r5_cutoff"⟩

def biasedValueCutStart (d : Scratch) := ((biasedSortedValue d).surfaceBody.drop 5).take 2
def biasedValueCutLoop (d : Scratch) :=
  match ((biasedSortedValue d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def biasedValueCutTail (d : Scratch) := (biasedSortedValue d).surfaceBody.drop 8

theorem biasedValueCut_split (d : Scratch) :
    biasedValueRankAfterRank d=biasedValueCutStart d++
      [.forRangeDyn biasedValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (biasedValueCutLoop d)]++
      biasedValueCutTail d := rfl

def biasedValueCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedValueRanks d s values ranks) :
    {t : State α // run M (biasedValueCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [biasedValueRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [biasedValueCutStart,biasedSortedValue,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem biasedValueCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedValueRanks d s values ranks) :
    CutReady biasedValueRanks biasedValueCuts (biasedValueCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [biasedValueRanks] at hz hl
  constructor <;> simp [biasedValueCutSetup,biasedValueRanks,biasedValueCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem biasedValueCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedValueRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (biasedValueCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [biasedValueRanks] at hz hRank
  simp [biasedValueCutStart,biasedSortedValue,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem biasedValueCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedValueRanks d s values ranks) :
    (biasedValueCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def biasedValueCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady biasedValueRanks biasedValueCuts s chosen acc) :
    {t : State α // run M (biasedValueCutLoop d)
       (s.setReg biasedValueCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [biasedValueRanks,biasedValueCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [biasedValueCutLoop,biasedSortedValue,biasedValueCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem biasedValueCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady biasedValueRanks biasedValueCuts s chosen acc) :
    CutReady biasedValueRanks biasedValueCuts (biasedValueCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [biasedValueRanks,biasedValueCuts] at hz hl hsel hc
  constructor <;>
    simp [biasedValueCutStep,biasedValueRanks,biasedValueCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem biasedValueCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady biasedValueRanks biasedValueCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (biasedValueCutLoop d)
      (s.setReg biasedValueCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [biasedValueRanks,biasedValueCuts] at hl hsel hc
  simp [biasedValueCutLoop,biasedSortedValue,biasedValueCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem biasedValueCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady biasedValueRanks biasedValueCuts s chosen acc) :
    (biasedValueCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean biasedValueCut_setup_ready
#axiomsClean biasedValueCut_setup_safe
#axiomsClean biasedValueCut_step_ready
#axiomsClean biasedValueCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedIndexRank

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def biasedIndexCuts : CutNames := ⟨"r6_selected","r6_value","r6_cutoff"⟩

def biasedIndexCutStart (d : Scratch) := ((biasedSortedIndex d).surfaceBody.drop 5).take 2
def biasedIndexCutLoop (d : Scratch) :=
  match ((biasedSortedIndex d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def biasedIndexCutTail (d : Scratch) := (biasedSortedIndex d).surfaceBody.drop 8

theorem biasedIndexCut_split (d : Scratch) :
    biasedIndexRankAfterRank d=biasedIndexCutStart d++
      [.forRangeDyn biasedIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (biasedIndexCutLoop d)]++
      biasedIndexCutTail d := rfl

def biasedIndexCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedIndexRanks d s values ranks) :
    {t : State α // run M (biasedIndexCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [biasedIndexRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [biasedIndexCutStart,biasedSortedIndex,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem biasedIndexCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedIndexRanks d s values ranks) :
    CutReady biasedIndexRanks biasedIndexCuts (biasedIndexCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [biasedIndexRanks] at hz hl
  constructor <;> simp [biasedIndexCutSetup,biasedIndexRanks,biasedIndexCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem biasedIndexCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedIndexRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (biasedIndexCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [biasedIndexRanks] at hz hRank
  simp [biasedIndexCutStart,biasedSortedIndex,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem biasedIndexCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady biasedIndexRanks d s values ranks) :
    (biasedIndexCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def biasedIndexCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady biasedIndexRanks biasedIndexCuts s chosen acc) :
    {t : State α // run M (biasedIndexCutLoop d)
       (s.setReg biasedIndexCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [biasedIndexRanks,biasedIndexCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [biasedIndexCutLoop,biasedSortedIndex,biasedIndexCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem biasedIndexCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady biasedIndexRanks biasedIndexCuts s chosen acc) :
    CutReady biasedIndexRanks biasedIndexCuts (biasedIndexCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [biasedIndexRanks,biasedIndexCuts] at hz hl hsel hc
  constructor <;>
    simp [biasedIndexCutStep,biasedIndexRanks,biasedIndexCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem biasedIndexCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady biasedIndexRanks biasedIndexCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (biasedIndexCutLoop d)
      (s.setReg biasedIndexCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [biasedIndexRanks,biasedIndexCuts] at hl hsel hc
  simp [biasedIndexCutLoop,biasedSortedIndex,biasedIndexCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem biasedIndexCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady biasedIndexRanks biasedIndexCuts s chosen acc) :
    (biasedIndexCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean biasedIndexCut_setup_ready
#axiomsClean biasedIndexCut_setup_safe
#axiomsClean biasedIndexCut_step_ready
#axiomsClean biasedIndexCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

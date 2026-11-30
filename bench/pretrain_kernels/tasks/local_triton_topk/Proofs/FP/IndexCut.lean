import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.IndexRank

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def indexCutStart (d : Scratch) := ((stage4 d).surfaceBody.drop 5).take 2
def indexCutLoop (d : Scratch) :=
  match ((stage4 d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def indexCutTail (d : Scratch) := (stage4 d).surfaceBody.drop 8

theorem indexCut_split (d : Scratch) :
    indexRankAfterRank d=indexCutStart d++
      [.forRangeDyn indexCuts.cutoff (.constNat 0) (.constNat 4096) (.constNat 1) (indexCutLoop d)]++
      indexCutTail d := rfl

def indexCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady indexRanks d s values ranks) :
    {t : State α // run M (indexCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [indexRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [indexCutStart,stage4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem indexCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady indexRanks d s values ranks) :
    CutReady indexRanks indexCuts (indexCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [indexRanks] at hz hl
  constructor <;> simp [indexCutSetup,indexRanks,indexCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem indexCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady indexRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (indexCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [indexRanks] at hz hRank
  simp [indexCutStart,stage4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem indexCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady indexRanks d s values ranks) :
    (indexCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def indexCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady indexRanks indexCuts s chosen acc) :
    {t : State α // run M (indexCutLoop d)
       (s.setReg indexCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [indexRanks,indexCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [indexCutLoop,stage4,indexCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem indexCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady indexRanks indexCuts s chosen acc) :
    CutReady indexRanks indexCuts (indexCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [indexRanks,indexCuts] at hz hl hsel hc
  constructor <;>
    simp [indexCutStep,indexRanks,indexCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem indexCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady indexRanks indexCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (indexCutLoop d)
      (s.setReg indexCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [indexRanks,indexCuts] at hl hsel hc
  simp [indexCutLoop,stage4,indexCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem indexCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady indexRanks indexCuts s chosen acc) :
    (indexCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean indexCut_setup_ready
#axiomsClean indexCut_setup_safe
#axiomsClean indexCut_step_ready
#axiomsClean indexCut_step_safe
end
end VeriTile.Triton.FP.StableTopKScratch

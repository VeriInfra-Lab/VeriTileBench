import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftValueRank
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def auxLeftValueCuts : CutNames := ⟨"r7_selected","r7_value","r7_cutoff"⟩

def auxLeftValueCutStart (d : Scratch) := ((auxLeftSortedValue d).surfaceBody.drop 5).take 2
def auxLeftValueCutLoop (d : Scratch) :=
  match ((auxLeftSortedValue d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def auxLeftValueCutTail (d : Scratch) := (auxLeftSortedValue d).surfaceBody.drop 8

theorem auxLeftValueCut_split (d : Scratch) :
    auxLeftValueRankAfterRank d=auxLeftValueCutStart d++
      [.forRangeDyn auxLeftValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxLeftValueCutLoop d)]++
      auxLeftValueCutTail d := rfl

def auxLeftValueCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftValueRanks d s values ranks) :
    {t : State α // run M (auxLeftValueCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxLeftValueRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [auxLeftValueCutStart,auxLeftSortedValue,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem auxLeftValueCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftValueRanks d s values ranks) :
    CutReady auxLeftValueRanks auxLeftValueCuts (auxLeftValueCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [auxLeftValueRanks] at hz hl
  constructor <;> simp [auxLeftValueCutSetup,auxLeftValueRanks,auxLeftValueCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxLeftValueCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftValueRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxLeftValueCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxLeftValueRanks] at hz hRank
  simp [auxLeftValueCutStart,auxLeftSortedValue,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem auxLeftValueCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftValueRanks d s values ranks) :
    (auxLeftValueCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def auxLeftValueCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxLeftValueRanks auxLeftValueCuts s chosen acc) :
    {t : State α // run M (auxLeftValueCutLoop d)
       (s.setReg auxLeftValueCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxLeftValueRanks,auxLeftValueCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [auxLeftValueCutLoop,auxLeftSortedValue,auxLeftValueCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem auxLeftValueCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxLeftValueRanks auxLeftValueCuts s chosen acc) :
    CutReady auxLeftValueRanks auxLeftValueCuts (auxLeftValueCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxLeftValueRanks,auxLeftValueCuts] at hz hl hsel hc
  constructor <;>
    simp [auxLeftValueCutStep,auxLeftValueRanks,auxLeftValueCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxLeftValueCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxLeftValueRanks auxLeftValueCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxLeftValueCutLoop d)
      (s.setReg auxLeftValueCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxLeftValueRanks,auxLeftValueCuts] at hl hsel hc
  simp [auxLeftValueCutLoop,auxLeftSortedValue,auxLeftValueCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem auxLeftValueCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady auxLeftValueRanks auxLeftValueCuts s chosen acc) :
    (auxLeftValueCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean auxLeftValueCut_setup_ready
#axiomsClean auxLeftValueCut_setup_safe
#axiomsClean auxLeftValueCut_step_ready
#axiomsClean auxLeftValueCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

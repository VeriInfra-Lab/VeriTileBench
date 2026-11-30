import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightIndexRank
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def auxRightIndexCuts : CutNames := ⟨"r5_selected","r5_value","r5_cutoff"⟩

def auxRightIndexCutStart (d : Scratch) := ((auxRightSortedIndex d).surfaceBody.drop 5).take 2
def auxRightIndexCutLoop (d : Scratch) :=
  match ((auxRightSortedIndex d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def auxRightIndexCutTail (d : Scratch) := (auxRightSortedIndex d).surfaceBody.drop 8

theorem auxRightIndexCut_split (d : Scratch) :
    auxRightIndexRankAfterRank d=auxRightIndexCutStart d++
      [.forRangeDyn auxRightIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxRightIndexCutLoop d)]++
      auxRightIndexCutTail d := rfl

def auxRightIndexCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightIndexRanks d s values ranks) :
    {t : State α // run M (auxRightIndexCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxRightIndexRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [auxRightIndexCutStart,auxRightSortedIndex,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem auxRightIndexCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightIndexRanks d s values ranks) :
    CutReady auxRightIndexRanks auxRightIndexCuts (auxRightIndexCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [auxRightIndexRanks] at hz hl
  constructor <;> simp [auxRightIndexCutSetup,auxRightIndexRanks,auxRightIndexCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxRightIndexCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightIndexRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxRightIndexCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxRightIndexRanks] at hz hRank
  simp [auxRightIndexCutStart,auxRightSortedIndex,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem auxRightIndexCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightIndexRanks d s values ranks) :
    (auxRightIndexCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def auxRightIndexCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxRightIndexRanks auxRightIndexCuts s chosen acc) :
    {t : State α // run M (auxRightIndexCutLoop d)
       (s.setReg auxRightIndexCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxRightIndexRanks,auxRightIndexCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [auxRightIndexCutLoop,auxRightSortedIndex,auxRightIndexCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem auxRightIndexCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxRightIndexRanks auxRightIndexCuts s chosen acc) :
    CutReady auxRightIndexRanks auxRightIndexCuts (auxRightIndexCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxRightIndexRanks,auxRightIndexCuts] at hz hl hsel hc
  constructor <;>
    simp [auxRightIndexCutStep,auxRightIndexRanks,auxRightIndexCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxRightIndexCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxRightIndexRanks auxRightIndexCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxRightIndexCutLoop d)
      (s.setReg auxRightIndexCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxRightIndexRanks,auxRightIndexCuts] at hl hsel hc
  simp [auxRightIndexCutLoop,auxRightSortedIndex,auxRightIndexCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem auxRightIndexCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady auxRightIndexRanks auxRightIndexCuts s chosen acc) :
    (auxRightIndexCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean auxRightIndexCut_setup_ready
#axiomsClean auxRightIndexCut_setup_safe
#axiomsClean auxRightIndexCut_step_ready
#axiomsClean auxRightIndexCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

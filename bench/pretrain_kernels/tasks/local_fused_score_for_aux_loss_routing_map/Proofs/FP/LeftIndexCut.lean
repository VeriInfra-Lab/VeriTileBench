import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftIndexRank
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def auxLeftIndexCuts : CutNames := ⟨"r8_selected","r8_value","r8_cutoff"⟩

def auxLeftIndexCutStart (d : Scratch) := ((auxLeftSortedIndex d).surfaceBody.drop 5).take 2
def auxLeftIndexCutLoop (d : Scratch) :=
  match ((auxLeftSortedIndex d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def auxLeftIndexCutTail (d : Scratch) := (auxLeftSortedIndex d).surfaceBody.drop 8

theorem auxLeftIndexCut_split (d : Scratch) :
    auxLeftIndexRankAfterRank d=auxLeftIndexCutStart d++
      [.forRangeDyn auxLeftIndexCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxLeftIndexCutLoop d)]++
      auxLeftIndexCutTail d := rfl

def auxLeftIndexCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftIndexRanks d s values ranks) :
    {t : State α // run M (auxLeftIndexCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxLeftIndexRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [auxLeftIndexCutStart,auxLeftSortedIndex,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem auxLeftIndexCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftIndexRanks d s values ranks) :
    CutReady auxLeftIndexRanks auxLeftIndexCuts (auxLeftIndexCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [auxLeftIndexRanks] at hz hl
  constructor <;> simp [auxLeftIndexCutSetup,auxLeftIndexRanks,auxLeftIndexCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxLeftIndexCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftIndexRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxLeftIndexCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxLeftIndexRanks] at hz hRank
  simp [auxLeftIndexCutStart,auxLeftSortedIndex,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem auxLeftIndexCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxLeftIndexRanks d s values ranks) :
    (auxLeftIndexCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def auxLeftIndexCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxLeftIndexRanks auxLeftIndexCuts s chosen acc) :
    {t : State α // run M (auxLeftIndexCutLoop d)
       (s.setReg auxLeftIndexCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxLeftIndexRanks,auxLeftIndexCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [auxLeftIndexCutLoop,auxLeftSortedIndex,auxLeftIndexCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem auxLeftIndexCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxLeftIndexRanks auxLeftIndexCuts s chosen acc) :
    CutReady auxLeftIndexRanks auxLeftIndexCuts (auxLeftIndexCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxLeftIndexRanks,auxLeftIndexCuts] at hz hl hsel hc
  constructor <;>
    simp [auxLeftIndexCutStep,auxLeftIndexRanks,auxLeftIndexCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxLeftIndexCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxLeftIndexRanks auxLeftIndexCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxLeftIndexCutLoop d)
      (s.setReg auxLeftIndexCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxLeftIndexRanks,auxLeftIndexCuts] at hl hsel hc
  simp [auxLeftIndexCutLoop,auxLeftSortedIndex,auxLeftIndexCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem auxLeftIndexCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady auxLeftIndexRanks auxLeftIndexCuts s chosen acc) :
    (auxLeftIndexCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean auxLeftIndexCut_setup_ready
#axiomsClean auxLeftIndexCut_setup_safe
#axiomsClean auxLeftIndexCut_step_ready
#axiomsClean auxLeftIndexCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

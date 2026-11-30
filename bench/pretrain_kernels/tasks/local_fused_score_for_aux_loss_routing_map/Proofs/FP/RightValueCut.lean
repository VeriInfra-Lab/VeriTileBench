import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightValueRank
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def auxRightValueCuts : CutNames := ⟨"r4_selected","r4_value","r4_cutoff"⟩

def auxRightValueCutStart (d : Scratch) := ((auxRightSortedValue d).surfaceBody.drop 5).take 2
def auxRightValueCutLoop (d : Scratch) :=
  match ((auxRightSortedValue d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def auxRightValueCutTail (d : Scratch) := (auxRightSortedValue d).surfaceBody.drop 8

theorem auxRightValueCut_split (d : Scratch) :
    auxRightValueRankAfterRank d=auxRightValueCutStart d++
      [.forRangeDyn auxRightValueCuts.cutoff (.constNat 0) (.constNat 128) (.constNat 1) (auxRightValueCutLoop d)]++
      auxRightValueCutTail d := rfl

def auxRightValueCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightValueRanks d s values ranks) :
    {t : State α // run M (auxRightValueCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxRightValueRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [auxRightValueCutStart,auxRightSortedValue,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem auxRightValueCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightValueRanks d s values ranks) :
    CutReady auxRightValueRanks auxRightValueCuts (auxRightValueCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [auxRightValueRanks] at hz hl
  constructor <;> simp [auxRightValueCutSetup,auxRightValueRanks,auxRightValueCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxRightValueCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightValueRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxRightValueCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [auxRightValueRanks] at hz hRank
  simp [auxRightValueCutStart,auxRightSortedValue,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem auxRightValueCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady auxRightValueRanks d s values ranks) :
    (auxRightValueCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def auxRightValueCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxRightValueRanks auxRightValueCuts s chosen acc) :
    {t : State α // run M (auxRightValueCutLoop d)
       (s.setReg auxRightValueCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxRightValueRanks,auxRightValueCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [auxRightValueCutLoop,auxRightSortedValue,auxRightValueCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem auxRightValueCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxRightValueRanks auxRightValueCuts s chosen acc) :
    CutReady auxRightValueRanks auxRightValueCuts (auxRightValueCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxRightValueRanks,auxRightValueCuts] at hz hl hsel hc
  constructor <;>
    simp [auxRightValueCutStep,auxRightValueRanks,auxRightValueCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem auxRightValueCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady auxRightValueRanks auxRightValueCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (auxRightValueCutLoop d)
      (s.setReg auxRightValueCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [auxRightValueRanks,auxRightValueCuts] at hl hsel hc
  simp [auxRightValueCutLoop,auxRightSortedValue,auxRightValueCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem auxRightValueCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady auxRightValueRanks auxRightValueCuts s chosen acc) :
    (auxRightValueCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean auxRightValueCut_setup_ready
#axiomsClean auxRightValueCut_setup_safe
#axiomsClean auxRightValueCut_step_ready
#axiomsClean auxRightValueCut_step_safe
end
end VeriTile.Triton.FP.RouterScratch

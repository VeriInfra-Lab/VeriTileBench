import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.CutCore
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ValueRank

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def valueCutStart (d : Scratch) := ((stage3 d).surfaceBody.drop 5).take 2
def valueCutLoop (d : Scratch) :=
  match ((stage3 d).surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def valueCutTail (d : Scratch) := (stage3 d).surfaceBody.drop 8

theorem valueCut_split (d : Scratch) :
    valueRankAfterRank d=valueCutStart d++
      [.forRangeDyn valueCuts.cutoff (.constNat 0) (.constNat 4096) (.constNat 1) (valueCutLoop d)]++
      valueCutTail d := rfl

def valueCutSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady valueRanks d s values ranks) :
    {t : State α // run M (valueCutStart d) s=some t} := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [valueRanks] at hz hRank
  refine ⟨?_,?_⟩
  swap
  simp [valueCutStart,stage3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]
  rfl

theorem valueCut_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady valueRanks d s values ranks) :
    CutReady valueRanks valueCuts (valueCutSetup M d s values ranks ready).val
      (selectedRanks ranks) (fun _=>0) := by
  have hz := ready.z
  have hl := ready.lane
  dsimp [valueRanks] at hz hl
  constructor <;> simp [valueCutSetup,valueRanks,valueCuts,State.setReg,hz,hl,
    selectedRanks,integralMod,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem valueCut_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady valueRanks d s values ranks)
    (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (valueCutStart d) s := by
  have hz := ready.z
  have hRank := ready.rank
  dsimp [valueRanks] at hz hRank
  simp [valueCutStart,stage3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hRank]

theorem valueCut_setup_memory {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (ranks : RankTile α) (ready : RankReady valueRanks d s values ranks) :
    (valueCutSetup M d s values ranks ready).val.mem=s.mem := rfl

def valueCutStep {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady valueRanks valueCuts s chosen acc) :
    {t : State α // run M (valueCutLoop d)
       (s.setReg valueCuts.cutoff .nat [] (fun _=>cur))=some t} := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [valueRanks,valueCuts] at hl hsel hc
  refine ⟨?_,?_⟩
  swap
  simp [valueCutLoop,stage3,valueCuts,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hl,hsel,hc]
  rfl

theorem valueCut_step_ready {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady valueRanks valueCuts s chosen acc) :
    CutReady valueRanks valueCuts (valueCutStep M d s chosen acc cur ready).val chosen
      (advanceCut chosen cur acc) := by
  have hz := ready.z
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [valueRanks,valueCuts] at hz hl hsel hc
  constructor <;>
    simp [valueCutStep,valueRanks,valueCuts,State.setReg,hz,hl,hsel,hc,
      advanceCut,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  rfl

theorem valueCut_step_safe {α : Type} [Inhabited α] (M : Algebra α)
    (d : Scratch) (s : State α) (chosen : Picked α) (acc : IndexTile α) (cur : Nat)
    (ready : CutReady valueRanks valueCuts s chosen acc) (bounds : RegionName→Nat) :
    Safety.traceSafeList M bounds (valueCutLoop d)
      (s.setReg valueCuts.cutoff .nat [] (fun _=>cur)) := by
  have hl := ready.lane
  have hsel := ready.selected
  have hc := ready.count
  dsimp [valueRanks,valueCuts] at hl hsel hc
  simp [valueCutLoop,stage3,valueCuts,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,hl,hsel,hc]

theorem valueCut_step_mem {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (chosen : Picked α) (acc : IndexTile α) (cur : Nat) (ready : CutReady valueRanks valueCuts s chosen acc) :
    (valueCutStep M d s chosen acc cur ready).val.mem=s.mem := rfl

#axiomsClean valueCut_setup_ready
#axiomsClean valueCut_setup_safe
#axiomsClean valueCut_step_ready
#axiomsClean valueCut_step_safe
end
end VeriTile.Triton.FP.StableTopKScratch

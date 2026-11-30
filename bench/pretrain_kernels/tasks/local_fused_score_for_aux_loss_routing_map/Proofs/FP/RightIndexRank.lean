import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.RankCore
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def auxRightIndexRanks : RankNames := ⟨"r5_z","r5_lane","r5_row_values","r5_rank","r5_other"⟩

def auxRightIndexRankStart (d : Scratch) := (auxRightSortedIndex d).surfaceBody.take 4
def auxRightIndexRankLoop (d : Scratch) :=
  match ((auxRightSortedIndex d).surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def auxRightIndexRankAfterRank (d : Scratch) := (auxRightSortedIndex d).surfaceBody.drop 5

theorem auxRightIndexRank_split (d : Scratch) :
    (auxRightSortedIndex d).surfaceBody=auxRightIndexRankStart d++
      [.forRangeDyn auxRightIndexRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (auxRightIndexRankLoop d)]++
      auxRightIndexRankAfterRank d := rfl

def auxRightIndexRankSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (auxRightIndexRankStart d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [auxRightIndexRankStart,auxRightSortedIndex,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem auxRightIndexRank_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (h : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=values i)
    (loads : M.fp32Load=id) :
    RankReady auxRightIndexRanks d (auxRightIndexRankSetup M d s).val values (fun _=>0) := by
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [auxRightIndexRankSetup,auxRightIndexRanks,State.setReg]
  · simp [auxRightIndexRankSetup,auxRightIndexRanks,State.setReg]
  · simp only [auxRightIndexRankSetup,auxRightIndexRanks]
    simp [State.setReg,rankRows,cleanCell,readIndex,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,loads,id_eq,integralMod]
    exact funext (fun i=>h ⟨_,address_bound i.1.val i.2.1.val⟩)
  · simp [auxRightIndexRankSetup,auxRightIndexRanks,State.setReg]

theorem auxRightIndexRank_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList M b (auxRightIndexRankStart d) s := by
  simp [auxRightIndexRankStart,auxRightSortedIndex,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  intro i j
  exact (address_bound i.val j.val).trans_le bound

def auxRightIndexRankStep {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightIndexRanks d s values ranks) :
    {t : State α // run (model rest eq lt) (auxRightIndexRankLoop d)
      (s.setReg auxRightIndexRanks.other .nat [] (fun _=>other))=some t} := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxRightIndexRanks] at hz hl hr hRank
  refine ⟨?_,?_⟩
  swap
  simp [auxRightIndexRankLoop,auxRightSortedIndex,auxRightIndexRanks,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,comparison_lt,hz,hl,hr,hRank]
  rfl

theorem auxRightIndexRank_step_ready {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightIndexRanks d s values ranks) :
    RankReady auxRightIndexRanks d (auxRightIndexRankStep rest eq lt d s values ranks other ready).val values
      (advanceRank eq lt values other ranks) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxRightIndexRanks] at hz hl hr hRank
  refine ⟨ready.data,?_,?_,?_,?_⟩
  · simp [auxRightIndexRankStep,auxRightIndexRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxRightIndexRankStep,auxRightIndexRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxRightIndexRankStep,auxRightIndexRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxRightIndexRankStep,auxRightIndexRanks,State.setReg,hz,hl,hr,hRank]
    funext i
    have a := ready.data ⟨readIndex 128 256 i.1.val other,address_bound i.1.val other⟩
    simp only [readIndex] at a
    simpa [advanceRank,rankRows,cleanCell,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,
      TileShape.dropInsertedIndex,a,natLt,numeric]

theorem auxRightIndexRank_step_safe {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightIndexRanks d s values ranks) (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList (model rest eq lt) b (auxRightIndexRankLoop d)
      (s.setReg auxRightIndexRanks.other .nat [] (fun _=>other)) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxRightIndexRanks] at hz hl hr hRank
  simp [auxRightIndexRankLoop,auxRightSortedIndex,auxRightIndexRanks,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,numericEq,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,comparison_lt,hz,hl,hr,hRank]
  intro i
  exact (address_bound i.val other).trans_le bound

theorem auxRightIndexRank_step_mem {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightIndexRanks d s values ranks) :
    (auxRightIndexRankStep rest eq lt d s values ranks other ready).val.mem=s.mem := rfl

#axiomsClean auxRightIndexRank_setup_ready
#axiomsClean auxRightIndexRank_setup_safe
#axiomsClean auxRightIndexRank_step_ready
#axiomsClean auxRightIndexRank_step_safe
end
end VeriTile.Triton.FP.RouterScratch

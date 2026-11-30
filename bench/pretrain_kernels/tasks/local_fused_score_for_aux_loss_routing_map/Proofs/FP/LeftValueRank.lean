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

def auxLeftValueRanks : RankNames := ⟨"r7_z","r7_lane","r7_row_values","r7_rank","r7_other"⟩

def auxLeftValueRankStart (d : Scratch) := (auxLeftSortedValue d).surfaceBody.take 4
def auxLeftValueRankLoop (d : Scratch) :=
  match ((auxLeftSortedValue d).surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def auxLeftValueRankAfterRank (d : Scratch) := (auxLeftSortedValue d).surfaceBody.drop 5

theorem auxLeftValueRank_split (d : Scratch) :
    (auxLeftSortedValue d).surfaceBody=auxLeftValueRankStart d++
      [.forRangeDyn auxLeftValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (auxLeftValueRankLoop d)]++
      auxLeftValueRankAfterRank d := rfl

def auxLeftValueRankSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (auxLeftValueRankStart d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [auxLeftValueRankStart,auxLeftSortedValue,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem auxLeftValueRank_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (h : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=values i)
    (loads : M.fp32Load=id) :
    RankReady auxLeftValueRanks d (auxLeftValueRankSetup M d s).val values (fun _=>0) := by
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [auxLeftValueRankSetup,auxLeftValueRanks,State.setReg]
  · simp [auxLeftValueRankSetup,auxLeftValueRanks,State.setReg]
  · simp only [auxLeftValueRankSetup,auxLeftValueRanks]
    simp [State.setReg,rankRows,cleanCell,readIndex,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,loads,id_eq,integralMod]
    exact funext (fun i=>h ⟨_,address_bound i.1.val i.2.1.val⟩)
  · simp [auxLeftValueRankSetup,auxLeftValueRanks,State.setReg]

theorem auxLeftValueRank_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList M b (auxLeftValueRankStart d) s := by
  simp [auxLeftValueRankStart,auxLeftSortedValue,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  intro i j
  exact (address_bound i.val j.val).trans_le bound

def auxLeftValueRankStep {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxLeftValueRanks d s values ranks) :
    {t : State α // run (model rest eq lt) (auxLeftValueRankLoop d)
      (s.setReg auxLeftValueRanks.other .nat [] (fun _=>other))=some t} := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxLeftValueRanks] at hz hl hr hRank
  refine ⟨?_,?_⟩
  swap
  simp [auxLeftValueRankLoop,auxLeftSortedValue,auxLeftValueRanks,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,comparison_lt,hz,hl,hr,hRank]
  rfl

theorem auxLeftValueRank_step_ready {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxLeftValueRanks d s values ranks) :
    RankReady auxLeftValueRanks d (auxLeftValueRankStep rest eq lt d s values ranks other ready).val values
      (advanceRank eq lt values other ranks) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxLeftValueRanks] at hz hl hr hRank
  refine ⟨ready.data,?_,?_,?_,?_⟩
  · simp [auxLeftValueRankStep,auxLeftValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxLeftValueRankStep,auxLeftValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxLeftValueRankStep,auxLeftValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxLeftValueRankStep,auxLeftValueRanks,State.setReg,hz,hl,hr,hRank]
    funext i
    have a := ready.data ⟨readIndex 128 256 i.1.val other,address_bound i.1.val other⟩
    simp only [readIndex] at a
    simpa [advanceRank,rankRows,cleanCell,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,
      TileShape.dropInsertedIndex,a,natLt,numeric]

theorem auxLeftValueRank_step_safe {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxLeftValueRanks d s values ranks) (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList (model rest eq lt) b (auxLeftValueRankLoop d)
      (s.setReg auxLeftValueRanks.other .nat [] (fun _=>other)) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxLeftValueRanks] at hz hl hr hRank
  simp [auxLeftValueRankLoop,auxLeftSortedValue,auxLeftValueRanks,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,numericEq,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,comparison_lt,hz,hl,hr,hRank]
  intro i
  exact (address_bound i.val other).trans_le bound

theorem auxLeftValueRank_step_mem {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxLeftValueRanks d s values ranks) :
    (auxLeftValueRankStep rest eq lt d s values ranks other ready).val.mem=s.mem := rfl

#axiomsClean auxLeftValueRank_setup_ready
#axiomsClean auxLeftValueRank_setup_safe
#axiomsClean auxLeftValueRank_step_ready
#axiomsClean auxLeftValueRank_step_safe
end
end VeriTile.Triton.FP.RouterScratch

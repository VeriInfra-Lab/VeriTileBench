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

def auxRightValueRanks : RankNames := ⟨"r4_z","r4_lane","r4_row_values","r4_rank","r4_other"⟩

def auxRightValueRankStart (d : Scratch) := (auxRightSortedValue d).surfaceBody.take 4
def auxRightValueRankLoop (d : Scratch) :=
  match ((auxRightSortedValue d).surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def auxRightValueRankAfterRank (d : Scratch) := (auxRightSortedValue d).surfaceBody.drop 5

theorem auxRightValueRank_split (d : Scratch) :
    (auxRightSortedValue d).surfaceBody=auxRightValueRankStart d++
      [.forRangeDyn auxRightValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (auxRightValueRankLoop d)]++
      auxRightValueRankAfterRank d := rfl

def auxRightValueRankSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (auxRightValueRankStart d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [auxRightValueRankStart,auxRightSortedValue,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem auxRightValueRank_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (h : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=values i)
    (loads : M.fp32Load=id) :
    RankReady auxRightValueRanks d (auxRightValueRankSetup M d s).val values (fun _=>0) := by
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [auxRightValueRankSetup,auxRightValueRanks,State.setReg]
  · simp [auxRightValueRankSetup,auxRightValueRanks,State.setReg]
  · simp only [auxRightValueRankSetup,auxRightValueRanks]
    simp [State.setReg,rankRows,cleanCell,readIndex,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,loads,id_eq,integralMod]
    exact funext (fun i=>h ⟨_,address_bound i.1.val i.2.1.val⟩)
  · simp [auxRightValueRankSetup,auxRightValueRanks,State.setReg]

theorem auxRightValueRank_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList M b (auxRightValueRankStart d) s := by
  simp [auxRightValueRankStart,auxRightSortedValue,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  intro i j
  exact (address_bound i.val j.val).trans_le bound

def auxRightValueRankStep {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightValueRanks d s values ranks) :
    {t : State α // run (model rest eq lt) (auxRightValueRankLoop d)
      (s.setReg auxRightValueRanks.other .nat [] (fun _=>other))=some t} := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxRightValueRanks] at hz hl hr hRank
  refine ⟨?_,?_⟩
  swap
  simp [auxRightValueRankLoop,auxRightSortedValue,auxRightValueRanks,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,comparison_lt,hz,hl,hr,hRank]
  rfl

theorem auxRightValueRank_step_ready {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightValueRanks d s values ranks) :
    RankReady auxRightValueRanks d (auxRightValueRankStep rest eq lt d s values ranks other ready).val values
      (advanceRank eq lt values other ranks) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxRightValueRanks] at hz hl hr hRank
  refine ⟨ready.data,?_,?_,?_,?_⟩
  · simp [auxRightValueRankStep,auxRightValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxRightValueRankStep,auxRightValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxRightValueRankStep,auxRightValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [auxRightValueRankStep,auxRightValueRanks,State.setReg,hz,hl,hr,hRank]
    funext i
    have a := ready.data ⟨readIndex 128 256 i.1.val other,address_bound i.1.val other⟩
    simp only [readIndex] at a
    simpa [advanceRank,rankRows,cleanCell,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,
      TileShape.dropInsertedIndex,a,natLt,numeric]

theorem auxRightValueRank_step_safe {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightValueRanks d s values ranks) (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList (model rest eq lt) b (auxRightValueRankLoop d)
      (s.setReg auxRightValueRanks.other .nat [] (fun _=>other)) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [auxRightValueRanks] at hz hl hr hRank
  simp [auxRightValueRankLoop,auxRightSortedValue,auxRightValueRanks,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,numericEq,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,comparison_lt,hz,hl,hr,hRank]
  intro i
  exact (address_bound i.val other).trans_le bound

theorem auxRightValueRank_step_mem {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady auxRightValueRanks d s values ranks) :
    (auxRightValueRankStep rest eq lt d s values ranks other ready).val.mem=s.mem := rfl

#axiomsClean auxRightValueRank_setup_ready
#axiomsClean auxRightValueRank_setup_safe
#axiomsClean auxRightValueRank_step_ready
#axiomsClean auxRightValueRank_step_safe
end
end VeriTile.Triton.FP.RouterScratch

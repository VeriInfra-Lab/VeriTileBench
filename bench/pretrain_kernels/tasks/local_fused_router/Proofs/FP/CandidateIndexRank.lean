import bench.pretrain_kernels.tasks.local_route.Proofs.FP.RankCore
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def fusedIndexRanks : RankNames := ⟨"r2_z","r2_lane","r2_row_values","r2_rank","r2_other"⟩

def fusedIndexRankStart (d : Scratch) := (fusedSortedIndex d).surfaceBody.take 4
def fusedIndexRankLoop (d : Scratch) :=
  match ((fusedSortedIndex d).surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def fusedIndexRankAfterRank (d : Scratch) := (fusedSortedIndex d).surfaceBody.drop 5

theorem fusedIndexRank_split (d : Scratch) :
    (fusedSortedIndex d).surfaceBody=fusedIndexRankStart d++
      [.forRangeDyn fusedIndexRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (fusedIndexRankLoop d)]++
      fusedIndexRankAfterRank d := rfl

def fusedIndexRankSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (fusedIndexRankStart d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedIndexRankStart,fusedSortedIndex,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem fusedIndexRank_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (h : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=values i)
    (loads : M.fp32Load=id) :
    RankReady fusedIndexRanks d (fusedIndexRankSetup M d s).val values (fun _=>0) := by
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [fusedIndexRankSetup,fusedIndexRanks,State.setReg]
  · simp [fusedIndexRankSetup,fusedIndexRanks,State.setReg]
  · simp only [fusedIndexRankSetup,fusedIndexRanks]
    simp [State.setReg,rankRows,cleanCell,readIndex,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,loads,id_eq,integralMod]
    exact funext (fun i=>h ⟨_,address_bound i.1.val i.2.1.val⟩)
  · simp [fusedIndexRankSetup,fusedIndexRanks,State.setReg]

theorem fusedIndexRank_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList M b (fusedIndexRankStart d) s := by
  simp [fusedIndexRankStart,fusedSortedIndex,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  intro i j
  exact (address_bound i.val j.val).trans_le bound

def fusedIndexRankStep {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedIndexRanks d s values ranks) :
    {t : State α // run (model rest eq lt) (fusedIndexRankLoop d)
      (s.setReg fusedIndexRanks.other .nat [] (fun _=>other))=some t} := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [fusedIndexRanks] at hz hl hr hRank
  refine ⟨?_,?_⟩
  swap
  simp [fusedIndexRankLoop,fusedSortedIndex,fusedIndexRanks,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,comparison_lt,hz,hl,hr,hRank]
  rfl

theorem fusedIndexRank_step_ready {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedIndexRanks d s values ranks) :
    RankReady fusedIndexRanks d (fusedIndexRankStep rest eq lt d s values ranks other ready).val values
      (advanceRank eq lt values other ranks) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [fusedIndexRanks] at hz hl hr hRank
  refine ⟨ready.data,?_,?_,?_,?_⟩
  · simp [fusedIndexRankStep,fusedIndexRanks,State.setReg,hz,hl,hr,hRank]
  · simp [fusedIndexRankStep,fusedIndexRanks,State.setReg,hz,hl,hr,hRank]
  · simp [fusedIndexRankStep,fusedIndexRanks,State.setReg,hz,hl,hr,hRank]
  · simp [fusedIndexRankStep,fusedIndexRanks,State.setReg,hz,hl,hr,hRank]
    funext i
    have a := ready.data ⟨readIndex 128 256 i.1.val other,address_bound i.1.val other⟩
    simp only [readIndex] at a
    simpa [advanceRank,rankRows,cleanCell,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,
      TileShape.dropInsertedIndex,a,natLt,numeric]

theorem fusedIndexRank_step_safe {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedIndexRanks d s values ranks) (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList (model rest eq lt) b (fusedIndexRankLoop d)
      (s.setReg fusedIndexRanks.other .nat [] (fun _=>other)) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [fusedIndexRanks] at hz hl hr hRank
  simp [fusedIndexRankLoop,fusedSortedIndex,fusedIndexRanks,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,numericEq,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,comparison_lt,hz,hl,hr,hRank]
  intro i
  exact (address_bound i.val other).trans_le bound

theorem fusedIndexRank_step_mem {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedIndexRanks d s values ranks) :
    (fusedIndexRankStep rest eq lt d s values ranks other ready).val.mem=s.mem := rfl

#axiomsClean fusedIndexRank_setup_ready
#axiomsClean fusedIndexRank_setup_safe
#axiomsClean fusedIndexRank_step_ready
#axiomsClean fusedIndexRank_step_safe
end
end VeriTile.Triton.FP.RouterScratch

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

def fusedValueRanks : RankNames := ⟨"r1_z","r1_lane","r1_row_values","r1_rank","r1_other"⟩

def fusedValueRankStart (d : Scratch) := (fusedSortedValue d).surfaceBody.take 4
def fusedValueRankLoop (d : Scratch) :=
  match ((fusedSortedValue d).surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def fusedValueRankAfterRank (d : Scratch) := (fusedSortedValue d).surfaceBody.drop 5

theorem fusedValueRank_split (d : Scratch) :
    (fusedSortedValue d).surfaceBody=fusedValueRankStart d++
      [.forRangeDyn fusedValueRanks.other (.constNat 0) (.constNat 128) (.constNat 1) (fusedValueRankLoop d)]++
      fusedValueRankAfterRank d := rfl

def fusedValueRankSetup {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (fusedValueRankStart d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedValueRankStart,fusedSortedValue,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem fusedValueRank_setup_ready {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (values : Clean α) (h : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=values i)
    (loads : M.fp32Load=id) :
    RankReady fusedValueRanks d (fusedValueRankSetup M d s).val values (fun _=>0) := by
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [fusedValueRankSetup,fusedValueRanks,State.setReg]
  · simp [fusedValueRankSetup,fusedValueRanks,State.setReg]
  · simp only [fusedValueRankSetup,fusedValueRanks]
    simp [State.setReg,rankRows,cleanCell,readIndex,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      TileShape.dropInsertedIndex,loads,id_eq,integralMod]
    exact funext (fun i=>h ⟨_,address_bound i.1.val i.2.1.val⟩)
  · simp [fusedValueRankSetup,fusedValueRanks,State.setReg]

theorem fusedValueRank_setup_safe {α : Type} [Inhabited α] (M : Algebra α) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList M b (fusedValueRankStart d) s := by
  simp [fusedValueRankStart,fusedSortedValue,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  intro i j
  exact (address_bound i.val j.val).trans_le bound

def fusedValueRankStep {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedValueRanks d s values ranks) :
    {t : State α // run (model rest eq lt) (fusedValueRankLoop d)
      (s.setReg fusedValueRanks.other .nat [] (fun _=>other))=some t} := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [fusedValueRanks] at hz hl hr hRank
  refine ⟨?_,?_⟩
  swap
  simp [fusedValueRankLoop,fusedSortedValue,fusedValueRanks,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericEq,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,comparison_lt,hz,hl,hr,hRank]
  rfl

theorem fusedValueRank_step_ready {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedValueRanks d s values ranks) :
    RankReady fusedValueRanks d (fusedValueRankStep rest eq lt d s values ranks other ready).val values
      (advanceRank eq lt values other ranks) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [fusedValueRanks] at hz hl hr hRank
  refine ⟨ready.data,?_,?_,?_,?_⟩
  · simp [fusedValueRankStep,fusedValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [fusedValueRankStep,fusedValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [fusedValueRankStep,fusedValueRanks,State.setReg,hz,hl,hr,hRank]
  · simp [fusedValueRankStep,fusedValueRanks,State.setReg,hz,hl,hr,hRank]
    funext i
    have a := ready.data ⟨readIndex 128 256 i.1.val other,address_bound i.1.val other⟩
    simp only [readIndex] at a
    simpa [advanceRank,rankRows,cleanCell,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,
      TileShape.dropInsertedIndex,a,natLt,numeric]

theorem fusedValueRank_step_safe {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedValueRanks d s values ranks) (b : RegionName→Nat) (bound : 32768≤b d.clean) :
    Safety.traceSafeList (model rest eq lt) b (fusedValueRankLoop d)
      (s.setReg fusedValueRanks.other .nat [] (fun _=>other)) := by
  have hz := ready.z
  have hl := ready.lane
  have hr := ready.row
  have hRank := ready.rank
  dsimp [fusedValueRanks] at hz hl hr hRank
  simp [fusedValueRankLoop,fusedSortedValue,fusedValueRanks,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericLt,numericEq,natLt,bop,
    store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,comparison_lt,hz,hl,hr,hRank]
  intro i
  exact (address_bound i.val other).trans_le bound

theorem fusedValueRank_step_mem {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (values : Clean α) (ranks : RankTile α) (other : Nat)
    (ready : RankReady fusedValueRanks d s values ranks) :
    (fusedValueRankStep rest eq lt d s values ranks other ready).val.mem=s.mem := rfl

#axiomsClean fusedValueRank_setup_ready
#axiomsClean fusedValueRank_setup_safe
#axiomsClean fusedValueRank_step_ready
#axiomsClean fusedValueRank_step_safe
end
end VeriTile.Triton.FP.RouterScratch

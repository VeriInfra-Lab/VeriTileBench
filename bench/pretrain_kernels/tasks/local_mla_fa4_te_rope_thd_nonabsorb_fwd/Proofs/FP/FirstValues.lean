import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateFirstProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.FirstValues

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstRow (FirstRow)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstRow
  renaming weight16 → originWeight

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (n1 rows cols : Nat) : ComputeKernel :=
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  triton {
    r74_row = tl.arange($(rows))
    r74_col = tl.arange($(cols))
    r74_lane = tl.arange($(48))
    for r74_group in range($(8)) {
      r74_left = tl.load($(candidate_vto_copy_30_ptr) + (((((((r74_group % $(8)) * $(2304)) + (r74_row[:, None] * $(48)) + r74_lane[None, :]) / $(2304)) % $(8)) * $(2304)) + ((((((r74_group % $(8)) * $(2304)) + (r74_row[:, None] * $(48)) + r74_lane[None, :]) / $(48)) % $(48)) * $(48)) + ((((r74_group % $(8)) * $(2304)) + (r74_row[:, None] * $(48)) + r74_lane[None, :]) % $(48))), dtype=tl.bfloat16)
      r74_right = tl.load($(candidate_vbmm_3_ptr) + (((((((r74_group % $(8)) * $(n1)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(128)) % $(48)) * $(1024)) + ((((((r74_group % $(8)) * $(n1)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(n1)) % $(8)) * $(128)) + ((((r74_group % $(8)) * $(n1)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r74_value = tl.dot(r74_left, r74_right)
      r74_value = r74_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_5_ptr) + ((r74_group * $(n1)) + (r74_row[:, None] * $(128)) + r74_col[None, :]), r74_value)
    }
  }

theorem source (shifted : Bool) :
    (code 6144 48 128).surfaceBody = ((SourceLayout.candidateBody shifted).drop 381).take 4 := by
  cases shifted <;> rfl

def axesCode (n1 : Nat) (rows cols : Nat) := (code n1 rows cols).surfaceBody.take 3

def groupCode (n1 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((code n1 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (n1 : Nat) (rows cols : Nat) :
    (code n1 rows cols).surfaceBody = axesCode n1 rows cols ++
      [.forRangeDyn "r74_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode n1 rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r74_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r74_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [48] "r74_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode n1 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem axes_ready (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest n1 rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode n1 rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (groupCode n1 rows cols) (s.setReg "r74_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤48) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 18432≤b "candidate_vto_copy_30") (source1 : 131072≤b "candidate_vbmm_3") (out : 49152≤b "candidate_vbmm_5") (fixed_n1 : n1=6144) :
    Safety.traceSafeList (model rest) b (groupCode n1 rows cols) (s.setReg "r74_group" .nat [] (fun _=>group)) := by
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n1]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ source1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem keep_axes (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (group_run rest n1 rows cols s group axes).val := by
  constructor <;> simp [group_run,State.setReg,State.scatter_regs,axes.row,axes.col,axes.reduction]

def address {rows cols : Nat} (stride group : Nat) (i : TileIndex [rows,cols]) : Nat :=
  group*stride+i.1.val*128+i.2.1.val

theorem address_injective (rows cols stride group : Nat) (fit : cols≤128) :
    Function.Injective (@address rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (n1 : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"candidate_vbmm_5" ∨ ∀ i : TileIndex [rows,cols], off≠address n1 g i) :
    (group_run rest n1 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_5" (address n1 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private abbrev limits := BufferBounds.bounds



def ZeroRows (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 128), s.mem "candidate_vbmm_5" (g.val * 6144 + i.val) = bf plus16

private theorem product (i : Fin 48) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (originWeight i)) (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
  unfold originWeight
  split <;> decide +kernel

private theorem observed (M : Algebra Word) (s : State Word) (g : Fin 8) (axes : Axes 48 128 s)
    (probability : FirstRow s "candidate_vto_copy_30" 8 (fun i => bf (originWeight i)))
    (value : MemoryAs s "candidate_vbmm_3" 131072 (fun _ => bf plus16))
    (col : Fin 128) :
    (group_run M 6144 48 128 s g.val axes).val.mem "candidate_vbmm_5" (g.val * 6144 + col.val) =
      bf plus16 := by
  let i : TileIndex [48, 128] := (0, col, PUnit.unit)
  have same : address 6144 g.val i = g.val * 6144 + col.val := by simp [address, i]
  rw [← same]
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_5" (address 6144 g.val) _ _ i
    (address_injective 48 128 6144 g.val (by decide))]
  try dsimp only
  apply zero_result M
  intro j
  have gh := g.isLt
  have lane := j.isLt
  have gh2 := col.isLt
  let l := g.val % 8 * 2304 + j.val
  let r := g.val % 8 * 6144 + j.val * 128 + col.val
  have leftAddr : l / 2304 % 8 * 2304 + l / 48 % 48 * 48 + l % 48 = g.val * 2304 + j.val := by
    dsimp [l]
    omega
  have rightFit : r / 128 % 48 * 1024 + r / 6144 % 8 * 128 + r % 128 < 131072 := by omega
  change FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_30"
      (l / 2304 % 8 * 2304 + l / 48 % 48 * 48 + l % 48)).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vbmm_3"
      (r / 128 % 48 * 1024 + r / 6144 % 8 * 128 + r % 128)).read .bf16).bf) = zero32
  rw [leftAddr, probability g j, value _ rightFit, read_bf, read_bf]
  exact product j

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 48 128 t
  done : ∀ h < g, ∀ i : Fin 128, t.mem "candidate_vbmm_5" (h * 6144 + i.val) = bf plus16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_5" → t.mem r i = s.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word)
    (probability : FirstRow s "candidate_vto_copy_30" 8 (fun i => bf (originWeight i)))
    (value : MemoryAs s "candidate_vbmm_3" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((SourceLayout.candidateBody shifted).drop 381 |>.take 4) s t ∧
      ZeroRows t := by
  let a := prepare M 6144 48 128 s
  have introTrace : Trace (model M) limits (axesCode 6144 48 128) s a.val :=
    ⟨a.property, prepare_safe M 6144 48 128 s limits⟩
  have initialMem : a.val.mem = s.mem := by unfold a prepare; rfl
  have initial : Progress s 0 a.val :=
    ⟨axes_ready M 6144 48 128 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r pi _ => congrFun (congrFun initialMem r) pi⟩
  have controls (g : Nat) (state : State Word) (live : g < 8) (before : Progress s g state) :
      ∃ next, Trace (model M) limits (groupCode 6144 48 128)
        (state.setReg "r74_group" .nat [] (fun _ => g)) next ∧ Progress s (g + 1) next := by
    let next := group_run M 6144 48 128 state g before.axes
    have stepTrace : Trace (model M) limits (groupCode 6144 48 128)
        (state.setReg "r74_group" .nat [] (fun _ => g)) next.val :=
      ⟨next.property, group_safe M 6144 48 128 state g before.axes limits
        (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩
    refine ⟨next.val, stepTrace, keep_axes M 6144 48 128 state g before.axes, ?_, ?_⟩
    · intro h known j
      have jFit := j.isLt
      by_cases prev : h < g
      · have outside (i : TileIndex [48,128]) : h * 6144 + j.val ≠ address 6144 g i := by
          unfold address
          omega
        exact (frame M 6144 state g before.axes "candidate_vbmm_5" _
          (Or.inr outside)).trans (before.done h prev j)
      · have current : h = g := by omega
        subst h
        apply observed M state ⟨g, live⟩ before.axes _ _ j
        · intro group lane
          exact (before.frame "candidate_vto_copy_30" _ (by decide)).trans (probability group lane)
        · intro a ha
          exact (before.frame "candidate_vbmm_3" a (by decide)).trans (value a ha)
    · intro region i other
      exact (frame M 6144 state g before.axes region i (Or.inl other)).trans (before.frame region i other)
  obtain ⟨t, loop, known⟩ := indexed_loop (model M) limits
    "r74_group" 8 (groupCode 6144 48 128) (Progress s) a.val initial controls
  have total : Trace (model M) limits (code 6144 48 128).surfaceBody s t := by
    rw [partition]
    exact introTrace.concat loop
  rw [source shifted] at total
  exact ⟨t, total, fun g i => known.done g.val g.isLt i⟩

#axiomsClean source
#axiomsClean product
#axiomsClean observed
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.FirstValues

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateFirstProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.FirstValues

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelFirstRow (FirstRow)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelFirstRow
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
  let candidate_vto_copy_42_ptr : RegionName := "candidate_vto_copy_42"
  let candidate_vbmm_25_ptr : RegionName := "candidate_vbmm_25"
  let candidate_vbmm_27_ptr : RegionName := "candidate_vbmm_27"
  triton {
    r174_row = tl.arange($(rows))
    r174_col = tl.arange($(cols))
    r174_lane = tl.arange($(32))
    for r174_group in range($(8)) {
      r174_left = tl.load($(candidate_vto_copy_42_ptr) + (((((((r174_group % $(8)) * $(1024)) + (r174_row[:, None] * $(32)) + r174_lane[None, :]) / $(1024)) % $(8)) * $(1024)) + ((((((r174_group % $(8)) * $(1024)) + (r174_row[:, None] * $(32)) + r174_lane[None, :]) / $(32)) % $(32)) * $(32)) + ((((r174_group % $(8)) * $(1024)) + (r174_row[:, None] * $(32)) + r174_lane[None, :]) % $(32))), dtype=tl.bfloat16)
      r174_right = tl.load($(candidate_vbmm_25_ptr) + (((((((r174_group % $(8)) * $(n1)) + (r174_lane[:, None] * $(128)) + r174_col[None, :]) / $(128)) % $(32)) * $(1024)) + ((((((r174_group % $(8)) * $(n1)) + (r174_lane[:, None] * $(128)) + r174_col[None, :]) / $(n1)) % $(8)) * $(128)) + ((((r174_group % $(8)) * $(n1)) + (r174_lane[:, None] * $(128)) + r174_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r174_value = tl.dot(r174_left, r174_right)
      r174_value = r174_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_27_ptr) + ((r174_group * $(n1)) + (r174_row[:, None] * $(128)) + r174_col[None, :]), r174_value)
    }
  }

theorem source :
    (code 4096 32 128).surfaceBody = ((Kernels.candidate.surfaceBody).drop 873).take 4 := by
  rfl

def axesCode (n1 : Nat) (rows cols : Nat) := (code n1 rows cols).surfaceBody.take 3

def groupCode (n1 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((code n1 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (n1 : Nat) (rows cols : Nat) :
    (code n1 rows cols).surfaceBody = axesCode n1 rows cols ++
      [.forRangeDyn "r174_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode n1 rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r174_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r174_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [32] "r174_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode n1 rows cols) (s.setReg "r174_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (n1 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤32) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 8192≤b "candidate_vto_copy_42") (source1 : 98304≤b "candidate_vbmm_25") (out : 32768≤b "candidate_vbmm_27") (fixed_n1 : n1=4096) :
    Safety.traceSafeList (model rest) b (groupCode n1 rows cols) (s.setReg "r174_group" .nat [] (fun _=>group)) := by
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
    (outside : r≠"candidate_vbmm_27" ∨ ∀ i : TileIndex [rows,cols], off≠address n1 g i) :
    (group_run rest n1 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_27" (address n1 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private abbrev limits := local_mla_fa4_nonabsorb_seqused_fwd.BufferBounds.bounds



def ZeroRows (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 128), s.mem "candidate_vbmm_27" (g.val * 4096 + i.val) = bf plus16

private theorem product (i : Fin 32) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (originWeight i)) (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
  unfold originWeight
  split <;> decide +kernel

private theorem observed (M : Algebra Word) (s : State Word) (g : Fin 8) (axes : Axes 32 128 s)
    (probability : FirstRow s "candidate_vto_copy_42" 8 (fun i => bf (originWeight i)))
    (value : MemoryAs s "candidate_vbmm_25" 98304 (fun _ => bf plus16))
    (col : Fin 128) :
    (group_run M 4096 32 128 s g.val axes).val.mem "candidate_vbmm_27" (g.val * 4096 + col.val) =
      bf plus16 := by
  let i : TileIndex [32, 128] := (0, col, PUnit.unit)
  have same : address 4096 g.val i = g.val * 4096 + col.val := by simp [address, i]
  rw [← same]
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_27" (address 4096 g.val) _ _ i
    (address_injective 32 128 4096 g.val (by decide))]
  try dsimp only
  apply zero_result M
  intro j
  have gh := g.isLt
  have lane := j.isLt
  have gh2 := col.isLt
  let l := g.val % 8 * 1024 + j.val
  let r := g.val % 8 * 4096 + j.val * 128 + col.val
  have leftAddr : l / 1024 % 8 * 1024 + l / 32 % 32 * 32 + l % 32 = g.val * 1024 + j.val := by
    dsimp [l]
    omega
  have rightFit : r / 128 % 32 * 1024 + r / 4096 % 8 * 128 + r % 128 < 98304 := by omega
  change FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_42"
      (l / 1024 % 8 * 1024 + l / 32 % 32 * 32 + l % 32)).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vbmm_25"
      (r / 128 % 32 * 1024 + r / 4096 % 8 * 128 + r % 128)).read .bf16).bf) = zero32
  rw [leftAddr, probability g j, value _ rightFit, read_bf, read_bf]
  exact product j

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 32 128 t
  done : ∀ h < g, ∀ i : Fin 128, t.mem "candidate_vbmm_27" (h * 4096 + i.val) = bf plus16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_27" → t.mem r i = s.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (s : State Word)
    (probability : FirstRow s "candidate_vto_copy_42" 8 (fun i => bf (originWeight i)))
    (value : MemoryAs s "candidate_vbmm_25" 98304 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((Kernels.candidate.surfaceBody).drop 873 |>.take 4) s t ∧
      ZeroRows t := by
  let a := prepare M 4096 32 128 s
  have introTrace : Trace (model M) limits (axesCode 4096 32 128) s a.val :=
    ⟨a.property, prepare_safe M 4096 32 128 s limits⟩
  have initialMem : a.val.mem = s.mem := by unfold a prepare; rfl
  have initial : Progress s 0 a.val :=
    ⟨axes_ready M 4096 32 128 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r pi _ => congrFun (congrFun initialMem r) pi⟩
  have controls (g : Nat) (state : State Word) (live : g < 8) (before : Progress s g state) :
      ∃ next, Trace (model M) limits (groupCode 4096 32 128)
        (state.setReg "r174_group" .nat [] (fun _ => g)) next ∧ Progress s (g + 1) next := by
    let next := group_run M 4096 32 128 state g before.axes
    have stepTrace : Trace (model M) limits (groupCode 4096 32 128)
        (state.setReg "r174_group" .nat [] (fun _ => g)) next.val :=
      ⟨next.property, group_safe M 4096 32 128 state g before.axes limits
        (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩
    refine ⟨next.val, stepTrace, keep_axes M 4096 32 128 state g before.axes, ?_, ?_⟩
    · intro h known j
      have jFit := j.isLt
      by_cases prev : h < g
      · have outside (i : TileIndex [32,128]) : h * 4096 + j.val ≠ address 4096 g i := by
          unfold address
          omega
        exact (frame M 4096 state g before.axes "candidate_vbmm_27" _
          (Or.inr outside)).trans (before.done h prev j)
      · have current : h = g := by omega
        subst h
        apply observed M state ⟨g, live⟩ before.axes _ _ j
        · intro group lane
          exact (before.frame "candidate_vto_copy_42" _ (by decide)).trans (probability group lane)
        · intro a ha
          exact (before.frame "candidate_vbmm_25" a (by decide)).trans (value a ha)
    · intro region i other
      exact (frame M 4096 state g before.axes region i (Or.inl other)).trans (before.frame region i other)
  obtain ⟨t, loop, known⟩ := indexed_loop (model M) limits
    "r174_group" 8 (groupCode 4096 32 128) (Progress s) a.val initial controls
  have total : Trace (model M) limits (code 4096 32 128).surfaceBody s t := by
    rw [partition]
    exact introTrace.concat loop
  rw [source] at total
  exact ⟨t, total, fun g i => known.done g.val g.isLt i⟩

#axiomsClean source
#axiomsClean product
#axiomsClean observed
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.FirstValues

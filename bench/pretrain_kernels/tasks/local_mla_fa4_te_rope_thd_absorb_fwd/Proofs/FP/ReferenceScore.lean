import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceHeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceScore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ReferenceHeadConcat (HeadOrigin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (n0 n2 : Nat) (rows cols : Nat) : ComputeKernel :=
  let vcat_7_ptr : RegionName := "vcat_7"
  let vcat_8_ptr : RegionName := "vcat_8"
  let vbmm_2_ptr : RegionName := "vbmm_2"
  triton {
    r77_row = tl.arange($(rows))
    r77_col = tl.arange($(cols))
    r77_lane = tl.arange($(192))
    for r77_group in range($(8)) {
      r77_left = tl.load($(vcat_7_ptr) + (((((((r77_group % $(8)) * $(n0)) + (r77_row[:, None] * $(192)) + r77_lane[None, :]) / $(n0)) % $(8)) * $(n0)) + ((((((r77_group % $(8)) * $(n0)) + (r77_row[:, None] * $(192)) + r77_lane[None, :]) / $(192)) % $(128)) * $(192)) + ((((r77_group % $(8)) * $(n0)) + (r77_row[:, None] * $(192)) + r77_lane[None, :]) % $(192))), dtype=tl.bfloat16)
      r77_right = tl.load($(vcat_8_ptr) + (((((((r77_group % $(8)) * $(n0)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) / $(n0)) % $(8)) * $(n0)) + (((((r77_group % $(8)) * $(n0)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) % $(128)) * $(192)) + (((((r77_group % $(8)) * $(n0)) + (r77_lane[:, None] * $(128)) + r77_col[None, :]) / $(128)) % $(192))), dtype=tl.bfloat16)
      r77_value = tl.dot(r77_left, r77_right)
      r77_value = r77_value.to(tl.bfloat16)
      tl.store($(vbmm_2_ptr) + ((r77_group * $(n2)) + (r77_row[:, None] * $(128)) + r77_col[None, :]), r77_value)
    }
  }

theorem source (shifted : Bool) :
    (code 24576 16384 128 128).surfaceBody = ((SourceLayout.referenceBody shifted).drop 389).take 4 := by
  cases shifted <;> rfl

def axesCode (n0 n2 : Nat) (rows cols : Nat) := (code n0 n2 rows cols).surfaceBody.take 3

def groupCode (n0 n2 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((code n0 n2 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (n0 n2 : Nat) (rows cols : Nat) :
    (code n0 n2 rows cols).surfaceBody = axesCode n0 n2 rows cols ++
      [.forRangeDyn "r77_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode n0 n2 rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r77_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r77_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r77_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (n0 n2 : Nat) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode n0 n2 rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem axes_ready (rest : Algebra Word) (n0 n2 : Nat) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest n0 n2 rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (n0 n2 : Nat) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode n0 n2 rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

def group_run (rest : Algebra Word) (n0 n2 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (model rest) (groupCode n0 n2 rows cols) (s.setReg "r77_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (n0 n2 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤128) (colsFit : cols≤128) (groupFit : group<8)
    (source0 : 196608≤b "vcat_7") (source1 : 196608≤b "vcat_8") (out : 131072≤b "vbmm_2") (fixed_n0 : n0=24576) (fixed_n2 : n2=16384) :
    Safety.traceSafeList (model rest) b (groupCode n0 n2 rows cols) (s.setReg "r77_group" .nat [] (fun _=>group)) := by
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,axes.row,axes.col,axes.reduction]
  simp only [fixed_n0,fixed_n2]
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

theorem keep_axes (rest : Algebra Word) (n0 n2 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s) :
    Axes rows cols (group_run rest n0 n2 rows cols s group axes).val := by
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

theorem frame {rows cols : Nat} (rest : Algebra Word) (n0 n2 : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm_2" ∨ ∀ i : TileIndex [rows,cols], off≠address n2 g i) :
    (group_run rest n0 n2 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame "vbmm_2" (address n2 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _


private theorem word (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (row : 0 < rows) (col : 0 < cols) (colsFit : cols ≤ 128)
    (left : HeadOrigin s "vcat_7" Bool.true) (right : HeadOrigin s "vcat_8" Bool.false) :
    (group_run M 24576 16384 rows cols s 0 axes).val.mem "vbmm_2" 0 = bf positiveInf16 := by
  let i : TileIndex [rows, cols] := (⟨0, row⟩, ⟨0, col⟩, PUnit.unit)
  change (group_run M 24576 16384 rows cols s 0 axes).val.mem "vbmm_2" (address 16384 0 i) = _
  simp only [group_run]
  erw [State.scatter_readback "vbmm_2" (address 16384 0) _ _ i
    (address_injective rows cols 16384 0 colsFit)]
  apply RotaryDotWords.reference_score M (show 0 < 192 by decide)
  · simp only [i, Prod.fst, Fin.val_mk, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_mod, Nat.zero_div]
    rw [left.first, read_bf]
  · simp only [i, Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_mod, Nat.zero_div]
    rw [right.first, read_bf]
  · intro l later
    have lane := l.isLt
    have index : l.val / 24576 % 8 * 24576 + l.val / 192 % 128 * 192 + l.val % 192 = l.val := by omega
    simp only [i, Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [index]
    obtain ⟨sign, zero⟩ := left.later l later
    rw [zero, read_bf]
    exact ⟨sign, rfl⟩
  · intro l later
    have lane := l.isLt
    have index : l.val * 128 / 24576 % 8 * 24576 +
        l.val * 128 % 128 * 192 + l.val * 128 / 128 % 192 = l.val := by omega
    simp only [i, Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [index]
    obtain ⟨sign, zero⟩ := right.later l later
    rw [zero, read_bf]
    exact ⟨sign, rfl⟩

private theorem keep_head {s t : State Word} {region : RegionName} {side : Bool}
    (frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm_2" ∨ 131072 ≤ i → t.mem r i = s.mem r i)
    (same : region ≠ "vbmm_2") (data : HeadOrigin s region side) : HeadOrigin t region side where
  first := (frame region 0 (Or.inl same)).trans data.first
  later := by
    intro i beyond
    obtain ⟨sign, word⟩ := data.later i beyond
    exact ⟨sign, (frame region i.val (Or.inl same)).trans word⟩

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 128 128 t
  first : 0 < g → t.mem "vbmm_2" 0 = bf positiveInf16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm_2" ∨ 131072 ≤ i → t.mem r i = s.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (shifted : Bool) (s : State Word) (b : RegionName → Nat)
    (left : HeadOrigin s "vcat_7" Bool.true)
    (right : HeadOrigin s "vcat_8" Bool.false)
    (leftFit : 196608 ≤ b "vcat_7") (rightFit : 196608 ≤ b "vcat_8") (outFit : 131072 ≤ b "vbmm_2") :
    ∃ t, Trace (model M) b ((SourceLayout.referenceBody shifted).drop 389 |>.take 4) s t ∧ t.mem "vbmm_2" 0 = bf positiveInf16 := by
  let a := prepare M 24576 16384 128 128 s
  have axesTrace : Trace (model M) b (axesCode 24576 16384 128 128) s a.val :=
    ⟨a.property, prepare_safe M 24576 16384 128 128 s b⟩
  have same : a.val.mem = s.mem := by
    unfold a prepare
    rfl
  have initial : Progress s 0 a.val :=
    ⟨axes_ready M 24576 16384 128 128 s, fun h => False.elim (Nat.not_lt_zero _ h),
      fun r i _ => congrFun (congrFun same r) i⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
      ∃ t, Trace (model M) b (groupCode 24576 16384 128 128)
        (p.setReg "r77_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := group_run M 24576 16384 128 128 p g known.axes
    have step : Trace (model M) b (groupCode 24576 16384 128 128)
        (p.setReg "r77_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, group_safe M 24576 16384 128 128 p g known.axes b
        (by decide) (by decide) live leftFit rightFit outFit rfl rfl⟩
    refine ⟨t.val, step, keep_axes M 24576 16384 128 128 p g known.axes, ?_, ?_⟩
    · intro _
      by_cases first : g = 0
      · subst g
        exact word M 128 128 p known.axes (by decide) (by decide) (by decide)
          (keep_head known.frame (by decide) left) (keep_head known.frame (by decide) right)
      · have away (i : TileIndex [128,128]) : 0 ≠ address 16384 g i := by
          unfold address
          omega
        exact (frame M 24576 16384 p g known.axes "vbmm_2" 0
          (Or.inr away)).trans (known.first (by omega))
    · intro r i far
      have away : r ≠ "vbmm_2" ∨ ∀ j : TileIndex [128,128], i ≠ address 16384 g j := by
        refine far.imp_right (fun hi j => ?_)
        have row := j.1.isLt
        have col := j.2.1.isLt
        unfold address
        omega
      exact (frame M 24576 16384 p g known.axes r i away).trans (known.frame r i far)
  obtain ⟨t, loop, observed⟩ := indexed_loop (model M) b "r77_group" 8
    (groupCode 24576 16384 128 128) (Progress s) a.val initial advance
  rw [← source shifted, partition]
  exact ⟨t, axesTrace.concat loop, observed.first (by decide)⟩


#axiomsClean source
#axiomsClean group_safe
#axiomsClean word
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceScore

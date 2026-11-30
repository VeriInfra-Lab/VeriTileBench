import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceHeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceScore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ReferenceHeadConcat (HeadOrigin offset)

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
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r75_row = tl.arange($(rows))
    r75_col = tl.arange($(cols))
    r75_lane = tl.arange($(192))
    for r75_group in range($(8)) {
      r75_left = tl.load($(vcat_7_ptr) + (((((((r75_group % $(8)) * $(n0)) + (r75_row[:, None] * $(192)) + r75_lane[None, :]) / $(n0)) % $(8)) * $(n0)) + ((((((r75_group % $(8)) * $(n0)) + (r75_row[:, None] * $(192)) + r75_lane[None, :]) / $(192)) % $(288)) * $(192)) + ((((r75_group % $(8)) * $(n0)) + (r75_row[:, None] * $(192)) + r75_lane[None, :]) % $(192))), dtype=tl.bfloat16)
      r75_right = tl.load($(vcat_8_ptr) + (((((((r75_group % $(8)) * $(n0)) + (r75_lane[:, None] * $(288)) + r75_col[None, :]) / $(n0)) % $(8)) * $(n0)) + (((((r75_group % $(8)) * $(n0)) + (r75_lane[:, None] * $(288)) + r75_col[None, :]) % $(288)) * $(192)) + (((((r75_group % $(8)) * $(n0)) + (r75_lane[:, None] * $(288)) + r75_col[None, :]) / $(288)) % $(192))), dtype=tl.bfloat16)
      r75_value = tl.dot(r75_left, r75_right)
      r75_value = r75_value.to(tl.bfloat16)
      tl.store($(vbmm_ptr) + ((r75_group * $(n2)) + (r75_row[:, None] * $(288)) + r75_col[None, :]), r75_value)
    }
  }

theorem source :
    (code 55296 82944 288 288).surfaceBody = ((Kernels.original.surfaceBody).drop 380).take 4 := by
  rfl

def axesCode (n0 n2 : Nat) (rows cols : Nat) := (code n0 n2 rows cols).surfaceBody.take 3

def groupCode (n0 n2 : Nat) (rows cols : Nat) : List ComputeStmt :=
  match ((code n0 n2 rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem partition (n0 n2 : Nat) (rows cols : Nat) :
    (code n0 n2 rows cols).surfaceBody = axesCode n0 n2 rows cols ++
      [.forRangeDyn "r75_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode n0 n2 rows cols)] := rfl

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r75_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r75_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [192] "r75_lane"=some (fun i=>i.1.val)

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
    {t : State Word // run (model rest) (groupCode n0 n2 rows cols) (s.setReg "r75_group" .nat [] (fun _=>group))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [groupCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,axes.row,axes.col,axes.reduction]
  try rfl

theorem group_safe (rest : Algebra Word) (n0 n2 : Nat) (rows cols : Nat) (s : State Word) (group : Nat) (axes : Axes rows cols s)
    (b : RegionName→Nat) (rowsFit : rows≤288) (colsFit : cols≤288) (groupFit : group<8)
    (source0 : 442368≤b "vcat_7") (source1 : 442368≤b "vcat_8") (out : 663552≤b "vbmm") (fixed_n0 : n0=55296) (fixed_n2 : n2=82944) :
    Safety.traceSafeList (model rest) b (groupCode n0 n2 rows cols) (s.setReg "r75_group" .nat [] (fun _=>group)) := by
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
  group*stride+i.1.val*288+i.2.1.val

theorem address_injective (rows cols stride group : Nat) (fit : cols≤288) :
    Function.Injective (@address rows cols stride group) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

theorem frame {rows cols : Nat} (rest : Algebra Word) (n0 n2 : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r≠"vbmm" ∨ ∀ i : TileIndex [rows,cols], off≠address n2 g i) :
    (group_run rest n0 n2 rows cols s g axes).val.mem r off=s.mem r off := by
  simp only [group_run]
  exact State.scatter_frame "vbmm" (address n2 g) _ _ r off
    (outside.imp_right fun h i _ => h i) _


private theorem word (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (row : 192 < rows) (col : 0 < cols) (colsFit : cols ≤ 288)
    (left : HeadOrigin s "vcat_7" Bool.true) (right : HeadOrigin s "vcat_8" Bool.false) :
    (group_run M 55296 82944 rows cols s 0 axes).val.mem "vbmm" 55296 = bf positiveInf16 := by
  let i : TileIndex [rows, cols] := (⟨192, row⟩, ⟨0, col⟩, PUnit.unit)
  have selected : address 82944 0 i = 55296 := by norm_num [address, i]
  apply (congrArg (fun k => (group_run M 55296 82944 rows cols s 0 axes).val.mem "vbmm" k) selected.symm).trans
  simp only [group_run]
  erw [State.scatter_readback "vbmm" (address 82944 0) _ _ i
    (address_injective rows cols 82944 0 colsFit)]
  apply local_mla_fa4_te_rope_thd_absorb_fwd.RotaryDotWords.reference_score M (show 0 < 192 by decide)
  · simp only [i, Prod.fst, Fin.val_mk, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_mod, Nat.zero_div]
    have first := left.first
    change s.mem "vcat_7" 36864 = _ at first
    rw [show (192 * 192 / 55296 % 8 * 55296 + 192 * 192 / 192 % 288 * 192 + 192 * 192 % 192) = 36864 by decide, first, read_bf]
  · simp only [i, Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_mod, Nat.zero_div]
    have first := right.first
    change s.mem "vcat_8" 0 = _ at first
    rw [first, read_bf]
  · intro l later
    have lane := l.isLt
    have index : (192 * 192 + l.val) / 55296 % 8 * 55296 + (192 * 192 + l.val) / 192 % 288 * 192 + (192 * 192 + l.val) % 192 = 36864 + l.val := by omega
    simp only [i, Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [index]
    obtain ⟨sign, zero⟩ := left.later l later
    change s.mem "vcat_7" (36864 + l.val) = _ at zero
    rw [zero, read_bf]
    exact ⟨sign, rfl⟩
  · intro l later
    have lane := l.isLt
    have index : l.val * 288 / 55296 % 8 * 55296 +
        l.val * 288 % 288 * 192 + l.val * 288 / 288 % 192 = l.val := by omega
    simp only [i, Prod.fst, Prod.snd, Fin.val_mk, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [index]
    obtain ⟨sign, zero⟩ := right.later l later
    change s.mem "vcat_8" (0 + l.val) = _ at zero
    rw [Nat.zero_add] at zero
    rw [zero, read_bf]
    exact ⟨sign, rfl⟩

private theorem keep_head {s t : State Word} {region : RegionName} {side : Bool}
    (frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm" ∨ 663552 ≤ i → t.mem r i = s.mem r i)
    (same : region ≠ "vbmm") (data : HeadOrigin s region side) : HeadOrigin t region side where
  first := (frame region (offset side) (Or.inl same)).trans data.first
  later := by
    intro i beyond
    obtain ⟨sign, word⟩ := data.later i beyond
    exact ⟨sign, (frame region (offset side + i.val) (Or.inl same)).trans word⟩

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 288 288 t
  first : 0 < g → t.mem "vbmm" 55296 = bf positiveInf16
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "vbmm" ∨ 663552 ≤ i → t.mem r i = s.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (M : Algebra Word) (s : State Word) (b : RegionName → Nat)
    (left : HeadOrigin s "vcat_7" Bool.true)
    (right : HeadOrigin s "vcat_8" Bool.false)
    (leftFit : 442368 ≤ b "vcat_7") (rightFit : 442368 ≤ b "vcat_8") (outFit : 663552 ≤ b "vbmm") :
    ∃ t, Trace (model M) b ((Kernels.original.surfaceBody).drop 380 |>.take 4) s t ∧ t.mem "vbmm" 55296 = bf positiveInf16 := by
  let a := prepare M 55296 82944 288 288 s
  have axesTrace : Trace (model M) b (axesCode 55296 82944 288 288) s a.val :=
    ⟨a.property, prepare_safe M 55296 82944 288 288 s b⟩
  have same : a.val.mem = s.mem := by
    unfold a prepare
    rfl
  have initial : Progress s 0 a.val :=
    ⟨axes_ready M 55296 82944 288 288 s, fun h => False.elim (Nat.not_lt_zero _ h),
      fun r i _ => congrFun (congrFun same r) i⟩
  have advance (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
      ∃ t, Trace (model M) b (groupCode 55296 82944 288 288)
        (p.setReg "r75_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let t := group_run M 55296 82944 288 288 p g known.axes
    have step : Trace (model M) b (groupCode 55296 82944 288 288)
        (p.setReg "r75_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property, group_safe M 55296 82944 288 288 p g known.axes b
        (by decide) (by decide) live leftFit rightFit outFit rfl rfl⟩
    refine ⟨t.val, step, keep_axes M 55296 82944 288 288 p g known.axes, ?_, ?_⟩
    · intro _
      by_cases first : g = 0
      · subst g
        exact word M 288 288 p known.axes (by decide) (by decide) (by decide)
          (keep_head known.frame (by decide) left) (keep_head known.frame (by decide) right)
      · have away (i : TileIndex [288,288]) : 55296 ≠ address 82944 g i := by
          unfold address
          omega
        exact (frame M 55296 82944 p g known.axes "vbmm" 55296
          (Or.inr away)).trans (known.first (by omega))
    · intro r i far
      have away : r ≠ "vbmm" ∨ ∀ j : TileIndex [288,288], i ≠ address 82944 g j := by
        refine far.imp_right (fun hi j => ?_)
        have row := j.1.isLt
        have col := j.2.1.isLt
        unfold address
        omega
      exact (frame M 55296 82944 p g known.axes r i away).trans (known.frame r i far)
  obtain ⟨t, loop, observed⟩ := indexed_loop (model M) b "r75_group" 8
    (groupCode 55296 82944 288 288) (Progress s) a.val initial advance
  rw [← source, partition]
  exact ⟨t, axesTrace.concat loop, observed.first (by decide)⟩


#axiomsClean source
#axiomsClean group_safe
#axiomsClean word
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceScore

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.KeyReorder
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.WideDotWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice363

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (limits)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open ProjectionSource (body)
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices List.finRange
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values


namespace At363

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_2  : RegionName := "candidate_vbmm_2"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_2 := port_candidate_vbmm_2
  triton {
    r69_row = tl.arange($(rows))
    r69_col = tl.arange($(cols))
    r69_lane = tl.arange($(256))
    for r69_group in range($(1)) {
      r69_left = tl.load($(port_candidate_vindex_2) + ((((((r69_row[:, None] * $(256)) + r69_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r69_row[:, None] * $(256)) + r69_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r69_right = tl.load($(port_candidate_vto_copy_5) + ((((((r69_lane[:, None] * $(1024)) + r69_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r69_lane[:, None] * $(1024)) + r69_col[None, :]) % $(128)) * $(256)) + ((((r69_lane[:, None] * $(1024)) + r69_col[None, :]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r69_value = tl.dot(r69_left, r69_right)
      r69_value = r69_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_2) + ((r69_group * $(131072)) + (r69_row[:, None] * $(1024)) + r69_col[None, :]), r69_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 363 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r69_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r69_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r69_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Axes rows cols (prepare M rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Safety.traceSafeList (model M) limits (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r69_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r69_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1024) (groupFits : group < 1)
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_2)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) (seed group s) := by
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

private theorem keep_axes (M : Algebra Word) (rows cols : Nat)  (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 363 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r69_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

theorem address_injective (rows cols : Nat) (group : Nat) (fit : cols≤1024) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*131072+ j.1.val*1024+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*131072+ r.val*1024+c.val=group*131072+ r'.val*1024+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

def resultWord (idx : Nat) : Cell Word :=
  bf (headLane Bool.false (decide (idx % 128 = 0)))

private theorem word_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1024)
    (inputs : KeyReorder.Latent s KeyReorder.output)
    (weights : CandidateProjection.KeyWeights s) (i : TileIndex [rows,cols]) :
    (work rest rows cols s group axes).val.mem "candidate_vbmm_2" (group * 131072 + i.1.val * 1024 + i.2.1.val) =
      resultWord i.2.1.val := by
  simp only [work]
  erw [State.scatter_readback (shape := [rows, cols]) "candidate_vbmm_2"
    (fun j => group * 131072 + j.1.val * 1024 + j.2.1.val) _ _ i (address_injective rows cols group colsFit)]
  try dsimp only
  let r := i.1.val
  let c := i.2.1.val
  have rFit : r < 128 := i.1.isLt.trans_le rowsFit
  have cFit : c < 1024 := i.2.1.isLt.trans_le colsFit
  have lhs (l : Fin 256) :
      (s.mem "candidate_vindex_2" ((r * 256 + l.val) / 256 % 128 * 320 + (r * 256 + l.val) % 256)).read .bf16 =
        store16 one16 := by
    have hl := l.isLt
    have layout : (r * 256 + l.val) / 256 % 128 * 320 + (r * 256 + l.val) % 256 = r * 320 + l.val := by omega
    rw [layout, inputs (r * 320 + l.val) (by omega) (by omega), read_bf]
  let offset := 0
  let address (l : Nat) :=
    (l * 1024 + c) / 128 % 8 * 65536 + (l * 1024 + c) % 128 * 256 +
      (l * 1024 + c) / 1024 % 256 + offset
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_5" (address l.val)).read .bf16 =
        store16 (headLane Bool.false (decide (c % 128 = 0 ∧ l.val = 0))) := by
    have hl := l.isLt
    have layout : address l.val = c / 128 * 65536 + c % 128 * 256 + l.val + offset := by
      dsimp [address]
      omega
    have fits : address l.val < 524288 := by rw [layout]; dsimp [offset]; omega
    let selected : Prop := address l.val / 256 % 256 = 0 ∧ address l.val % 256 = 0
    have select : selected ↔ c % 128 = 0 ∧ l.val = 0 := by
      dsimp [selected]
      rw [layout]
      dsimp [offset]
      omega
    have raw : (s.mem "candidate_vto_copy_5" (address l.val)).read .bf16 =
        store16 (if selected then keyWord else plus16) := by
      rw [weights _ fits, read_bf]
    apply raw.trans
    apply congrArg store16
    have fixedTrue : headLane Bool.false Bool.true = keyWord := rfl
    have fixedFalse : headLane Bool.false Bool.false = plus16 := rfl
    by_cases active : c % 128 = 0 ∧ l.val = 0
    · exact (if_pos (select.mpr active)).trans
        ((congrArg (headLane Bool.false) (decide_eq_true active)).trans fixedTrue).symm
    · exact (if_neg (fun h => active (select.mp h))).trans
        ((congrArg (headLane Bool.false) (decide_eq_false active)).trans fixedFalse).symm
  unfold resultWord
  apply head_projection_word rest (show 0 < 256 by decide) _ _ _ Bool.false
  · intro l
    have hl := l.isLt
    have lane : (r * 256 + l.val) % 256 = l.val := by omega
    simpa only [port_candidate_vindex_2, r, Nat.mod_eq_of_lt hl, lane] using lhs l
  · simpa only [port_candidate_vto_copy_5, address, c, offset, Nat.add_zero,
      Fin.val_zero, and_true, true_and] using rhs (0 : Fin 256)
  · intro l nonzero
    simpa only [port_candidate_vto_copy_5, address, c, offset, Nat.add_zero,
      nonzero, and_false, decide_false, headLane, Bool.false_eq_true, if_false] using rhs l

attribute [local irreducible] prepare work in
theorem execute_words (rest : Algebra Word) (s : State Word)
    (latent : KeyReorder.Latent s KeyReorder.output) (weights : CandidateProjection.KeyWeights s) :
    ∃ t, Trace (model rest) limits (slice body 363 4) s t ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun idx => resultWord (idx % 1024)) := by
  let a := prepare rest 128 1024 s
  let valid := prepared rest 128 1024 s
  let t := work rest 128 1024 a.val 0 valid
  have first : Trace (model rest) limits (axesCode 128 1024) s a.val :=
    ⟨a.property, prepare_safe rest 128 1024 s⟩
  have middle : Trace (model rest) limits (workCode 128 1024) (seed 0 a.val) t.val :=
    ⟨t.property, work_safe rest 128 1024 a.val 0 valid (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have newLeft : KeyReorder.Latent a.val KeyReorder.output :=
    fun i hi lane => (congrFun (congrFun same _) i).trans (latent i hi lane)
  have newRight : CandidateProjection.KeyWeights a.val :=
    fun i hi => (congrFun (congrFun same _) i).trans (weights i hi)
  have actual := pin (first.concat (single_loop (model rest) limits "r69_group" _ _ _ middle))
    (partition 128 1024).symm
  refine ⟨t.val, pin actual exact_source, ?_⟩
  have each (i : TileIndex [128,1024]) :=
    word_at rest 128 1024 a.val 0 valid (by decide) (by decide) newLeft newRight i
  exact flattenWords (rows := 128) "candidate_vbmm_2" t.val (by decide : 0 < 1024)
    (fun i => resultWord i.val) (by intro i; simpa only [Nat.zero_mul, Nat.zero_add] using each i)

#axiomsClean word_at
#axiomsClean execute_words

end At363

namespace At367

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_3  : RegionName := "candidate_vbmm_3"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_3 := port_candidate_vbmm_3
  triton {
    r70_row = tl.arange($(rows))
    r70_col = tl.arange($(cols))
    r70_lane = tl.arange($(256))
    for r70_group in range($(1)) {
      r70_left = tl.load($(port_candidate_vindex_2) + ((((((r70_row[:, None] * $(256)) + r70_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r70_row[:, None] * $(256)) + r70_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r70_right = tl.load($(port_candidate_vto_copy_5) + ((((((r70_lane[:, None] * $(1024)) + r70_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r70_lane[:, None] * $(1024)) + r70_col[None, :]) % $(128)) * $(256)) + ((((r70_lane[:, None] * $(1024)) + r70_col[None, :]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r70_value = tl.dot(r70_left, r70_right)
      r70_value = r70_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_3) + ((r70_group * $(131072)) + (r70_row[:, None] * $(1024)) + r70_col[None, :]), r70_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 367 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r70_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r70_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r70_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Axes rows cols (prepare M rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Safety.traceSafeList (model M) limits (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r70_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r70_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1024) (groupFits : group < 1)
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_3)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) (seed group s) := by
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

private theorem keep_axes (M : Algebra Word) (rows cols : Nat)  (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 367 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r70_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

theorem address_injective (rows cols : Nat) (group : Nat) (fit : cols≤1024) :
    Function.Injective (fun j : TileIndex [rows,cols] => group*131072+ j.1.val*1024+j.2.1.val) := by
  intro ⟨r,c,u⟩ ⟨r',c',u'⟩ same
  have h1 := c.isLt
  have h2 := c'.isLt
  change group*131072+ r.val*1024+c.val=group*131072+ r'.val*1024+c'.val at same
  have a : r=r' := Fin.ext (by omega)
  have b : c=c' := Fin.ext (by omega)
  subst r'
  subst c'
  cases u
  cases u'
  rfl

def resultWord (idx : Nat) : Cell Word :=
  bf (headLane Bool.false (decide (False)))

private theorem word_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (group : Nat) (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1024)
    (inputs : KeyReorder.Latent s KeyReorder.output)
    (weights : CandidateProjection.KeyWeights s) (i : TileIndex [rows,cols]) :
    (work rest rows cols s group axes).val.mem "candidate_vbmm_3" (group * 131072 + i.1.val * 1024 + i.2.1.val) =
      resultWord i.2.1.val := by
  simp only [work]
  erw [State.scatter_readback (shape := [rows, cols]) "candidate_vbmm_3"
    (fun j => group * 131072 + j.1.val * 1024 + j.2.1.val) _ _ i (address_injective rows cols group colsFit)]
  try dsimp only
  let r := i.1.val
  let c := i.2.1.val
  have rFit : r < 128 := i.1.isLt.trans_le rowsFit
  have cFit : c < 1024 := i.2.1.isLt.trans_le colsFit
  have lhs (l : Fin 256) :
      (s.mem "candidate_vindex_2" ((r * 256 + l.val) / 256 % 128 * 320 + (r * 256 + l.val) % 256)).read .bf16 =
        store16 one16 := by
    have hl := l.isLt
    have layout : (r * 256 + l.val) / 256 % 128 * 320 + (r * 256 + l.val) % 256 = r * 320 + l.val := by omega
    rw [layout, inputs (r * 320 + l.val) (by omega) (by omega), read_bf]
  let offset := 32768
  let address (l : Nat) :=
    (l * 1024 + c) / 128 % 8 * 65536 + (l * 1024 + c) % 128 * 256 +
      (l * 1024 + c) / 1024 % 256 + offset
  have rhs (l : Fin 256) :
      (s.mem "candidate_vto_copy_5" (address l.val)).read .bf16 =
        store16 (headLane Bool.false (decide (False))) := by
    have hl := l.isLt
    have layout : address l.val = c / 128 * 65536 + c % 128 * 256 + l.val + offset := by
      dsimp [address]
      omega
    have fits : address l.val < 524288 := by rw [layout]; dsimp [offset]; omega
    rw [weights _ fits, read_bf, layout]
    dsimp [offset]
    have unselected :
        (c / 128 * 65536 + c % 128 * 256 + l.val + 32768) / 256 % 256 ≠ 0 := by omega
    rw [if_neg (fun h => unselected h.1)]
    rfl
  unfold resultWord
  apply head_projection_word rest (show 0 < 256 by decide) _ _ _ Bool.false
  · intro l
    have hl := l.isLt
    have lane : (r * 256 + l.val) % 256 = l.val := by omega
    simpa only [port_candidate_vindex_2, r, Nat.mod_eq_of_lt hl, lane] using lhs l
  · simpa only [port_candidate_vto_copy_5, address, c, offset] using rhs (0 : Fin 256)
  · intro l _
    simpa only [port_candidate_vto_copy_5, address, c, offset, headLane, decide_false, Bool.false_eq_true, if_false] using rhs l

attribute [local irreducible] prepare work in
theorem execute_words (rest : Algebra Word) (s : State Word)
    (latent : KeyReorder.Latent s KeyReorder.output) (weights : CandidateProjection.KeyWeights s) :
    ∃ t, Trace (model rest) limits (slice body 367 4) s t ∧
      MemoryAs t "candidate_vbmm_3" 131072 (fun idx => resultWord (idx % 1024)) := by
  let a := prepare rest 128 1024 s
  let valid := prepared rest 128 1024 s
  let t := work rest 128 1024 a.val 0 valid
  have first : Trace (model rest) limits (axesCode 128 1024) s a.val :=
    ⟨a.property, prepare_safe rest 128 1024 s⟩
  have middle : Trace (model rest) limits (workCode 128 1024) (seed 0 a.val) t.val :=
    ⟨t.property, work_safe rest 128 1024 a.val 0 valid (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have newLeft : KeyReorder.Latent a.val KeyReorder.output :=
    fun i hi lane => (congrFun (congrFun same _) i).trans (latent i hi lane)
  have newRight : CandidateProjection.KeyWeights a.val :=
    fun i hi => (congrFun (congrFun same _) i).trans (weights i hi)
  have actual := pin (first.concat (single_loop (model rest) limits "r70_group" _ _ _ middle))
    (partition 128 1024).symm
  refine ⟨t.val, pin actual exact_source, ?_⟩
  have each (i : TileIndex [128,1024]) :=
    word_at rest 128 1024 a.val 0 valid (by decide) (by decide) newLeft newRight i
  exact flattenWords (rows := 128) "candidate_vbmm_3" t.val (by decide : 0 < 1024)
    (fun i => resultWord i.val) (by intro i; simpa only [Nat.zero_mul, Nat.zero_add] using each i)

#axiomsClean word_at
#axiomsClean execute_words

end At367

namespace At391

private def port_candidate_vto_copy_29  : RegionName := "candidate_vto_copy_29"
private def port_candidate_vto_copy_30  : RegionName := "candidate_vto_copy_30"
private def port_candidate_vbmm_4  : RegionName := "candidate_vbmm_4"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_29 := port_candidate_vto_copy_29
  let port_candidate_vto_copy_30 := port_candidate_vto_copy_30
  let port_candidate_vbmm_4 := port_candidate_vbmm_4
  triton {
    r75_row = tl.arange($(rows))
    r75_col = tl.arange($(cols))
    r75_lane = tl.arange($(192))
    for r75_group in range($(8)) {
      r75_left = tl.load($(port_candidate_vto_copy_29) + (((((((r75_group % $(8)) * $(2304)) + (r75_row[:, None] * $(192)) + r75_lane[None, :]) / $(2304)) % $(8)) * $(2304)) + ((((((r75_group % $(8)) * $(2304)) + (r75_row[:, None] * $(192)) + r75_lane[None, :]) / $(192)) % $(12)) * $(192)) + ((((r75_group % $(8)) * $(2304)) + (r75_row[:, None] * $(192)) + r75_lane[None, :]) % $(192))), dtype=tl.float32)
      r75_right = tl.load($(port_candidate_vto_copy_30) + (((((((r75_group % $(8)) * $(2304)) + (r75_lane[:, None] * $(12)) + r75_col[None, :]) / $(2304)) % $(8)) * $(2304)) + (((((r75_group % $(8)) * $(2304)) + (r75_lane[:, None] * $(12)) + r75_col[None, :]) % $(12)) * $(192)) + (((((r75_group % $(8)) * $(2304)) + (r75_lane[:, None] * $(12)) + r75_col[None, :]) / $(12)) % $(192))), dtype=tl.float32)
      r75_value = tl.dot(r75_left, r75_right)
      r75_value = r75_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_4) + ((r75_group * $(144)) + (r75_row[:, None] * $(12)) + r75_col[None, :]), r75_value)
    }
  }

private theorem exact_source  : (code 12 12).surfaceBody = slice body 391 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r75_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r75_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r75_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Axes rows cols (prepare M rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) :
    Safety.traceSafeList (model M) limits (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r75_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r75_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 12) (groupFits : group < 8)
    (in0 : 18432 ≤ limits (port_candidate_vto_copy_29)) (in1 : 18432 ≤ limits (port_candidate_vto_copy_30)) (out : 1152 ≤ limits (port_candidate_vbmm_4)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) (seed group s) := by
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

private theorem keep_axes (M : Algebra Word) (rows cols : Nat)  (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 391 4) s t := by
  let p := prepare M 12 12 s
  have initial : Trace (model M) limits (axesCode 12 12) s p.val :=
    ⟨p.property, prepare_safe M 12 12 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 12 u) :
      ∃ t, Trace (model M) limits (workCode 12 12) (seed g u) t ∧ Axes 12 12 t := by
    let t := work M 12 12 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 12 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 12 12 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r75_group"
    (workCode 12 12) 8 (fun _ u => Axes 12 12 u) advance 0 (by decide) p.val
    (prepared M 12 12 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 12).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)

structure Packed (s : State Word) (r : RegionName) (side : Bool) : Prop where
  first : ∀ g : Fin 8, s.mem r (g.val * 2304) = fp (FP.cast .fp32 .ieeeValue (headLane side Bool.true))
  later : ∀ (g : Fin 8) (j : Fin 192), j.val ≠ 0 →
    ∃ sign : Bool, s.mem r (g.val * 2304 + j.val) = fp (FP.Value.zero .fp32 sign)

abbrev QueryOrigin (s : State Word) := Packed s "candidate_vto_copy_29" Bool.true
abbrev KeyOrigin (s : State Word) := Packed s "candidate_vto_copy_30" Bool.false

private def address {rows cols : Nat} (g : Nat) (i : TileIndex [rows,cols]) : Nat :=
  g * 144 + i.1.val * 12 + i.2.1.val

private theorem address_injective (rows cols g : Nat) (fit : cols ≤ 12) :
    Function.Injective (@address rows cols g) := by
  intro x y eq
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at eq
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem frame (M : Algebra Word) (s : State Word) (g : Nat) (axes : Axes 12 12 s)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vbmm_4" ∨ ∀ j : TileIndex [12,12], i ≠ address g j) :
    (work M 12 12 s g axes).val.mem r i = s.mem r i := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_4" (address g) _ _ r i
    (outside.imp_right fun failed j _ => failed j) _

private theorem score_at (M : Algebra Word) (s : State Word) (rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (fit : cols ≤ 12)
    (i : TileIndex [rows,cols]) (firstRow : i.1.val = 0) (firstColumn : i.2.1.val = 0)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (work M rows cols s g.val axes).val.mem "candidate_vbmm_4"
      (address g.val i) = fp scoreWord := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_4" (address g.val) _ _ i
    (address_injective rows cols g.val fit)]
  try dsimp only
  try simp only [canonical_fp32_load]
  have gFit := g.isLt
  let q (j : Fin 192) := g.val % 8 * 2304 + i.1.val * 192 + j.val
  let k (j : Fin 192) := g.val % 8 * 2304 + j.val * 12 + i.2.1.val
  have leftIndex (j : Fin 192) :
      q j / 2304 % 8 * 2304 + q j / 192 % 12 * 192 + q j % 192 = g.val * 2304 + j.val := by
    have lane := j.isLt
    dsimp only [q]
    rw [firstRow]
    omega
  have rightIndex (j : Fin 192) :
      k j / 2304 % 8 * 2304 + k j % 12 * 192 + k j / 12 % 192 = g.val * 2304 + j.val := by
    have lane := j.isLt
    dsimp only [k]
    rw [firstColumn]
    omega
  apply congrArg (Cell.mk .real)
  apply local_mla_fa4_te_rope_thd_nonabsorb_fwd.WideDotWords.observed M (by decide : 0 < 192)
  · change (s.mem "candidate_vto_copy_29" (q 0 / 2304 % 8 * 2304 +
      q 0 / 192 % 12 * 192 + q 0 % 192)).read .real = _
    rw [leftIndex, Fin.val_zero, Nat.add_zero, left.first g, read_fp]
  · change (s.mem "candidate_vto_copy_30" (k 0 / 2304 % 8 * 2304 +
      k 0 % 12 * 192 + k 0 / 12 % 192)).read .real = _
    rw [rightIndex, Fin.val_zero, Nat.add_zero, right.first g, read_fp]
  · intro j off
    change IsZero ((s.mem "candidate_vto_copy_29" (q j / 2304 % 8 * 2304 +
      q j / 192 % 12 * 192 + q j % 192)).read .real).f32
    obtain ⟨sign, word⟩ := left.later g j off
    rw [leftIndex, word, read_fp]
    exact ⟨sign, rfl⟩
  · intro j off
    change IsZero ((s.mem "candidate_vto_copy_30" (k j / 2304 % 8 * 2304 +
      k j % 12 * 192 + k j / 12 % 192)).read .real).f32
    obtain ⟨sign, word⟩ := right.later g j off
    rw [rightIndex, word, read_fp]
    exact ⟨sign, rfl⟩

private theorem keep_packed {s t : State Word} {r : RegionName} {side : Bool}
    (frame : ∀ (port : RegionName) (i : Nat), port ≠ "candidate_vbmm_4" → t.mem port i = s.mem port i)
    (outside : r ≠ "candidate_vbmm_4") (source : Packed s r side) :
    Packed t r side where
  first g := (frame r (g.val * 2304) outside).trans (source.first g)
  later g j off := by
    obtain ⟨sign, witness⟩ := source.later g j off
    exact ⟨sign, (frame r (g.val * 2304 + j.val) outside).trans witness⟩

private theorem score (M : Algebra Word) (s : State Word) (rows cols : Nat) (g : Fin 8)
    (axes : Axes rows cols s) (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 12)
    (left : QueryOrigin s) (right : KeyOrigin s) :
    (work M rows cols s g.val axes).val.mem "candidate_vbmm_4" (g.val * 144) =
      fp scoreWord := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  have origin : address g.val i = g.val * 144 := by
    simp [address, i]
  have word := score_at M s rows cols g axes fit i rfl rfl left right
  exact origin ▸ word

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 12 12 t
  reads : ∀ h < g, t.mem "candidate_vbmm_4" (h * 144) = fp scoreWord
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_4" → t.mem r i = s.mem r i

attribute [local irreducible] prepare work in
theorem execute_words (M : Algebra Word) (s : State Word) (left : QueryOrigin s) (right : KeyOrigin s) :
    ∃ t, Trace (model M) limits (slice body 391 4) s t ∧
      (∀ g : Fin 8, t.mem "candidate_vbmm_4" (g.val * 144) = fp scoreWord) ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_4" → t.mem r i = s.mem r i) := by
  let a := prepare M 12 12 s
  have initial : Trace (model M) limits (axesCode 12 12) s a.val :=
    ⟨a.property, prepare_safe M 12 12 s⟩
  have same : a.val.mem = s.mem := by
    unfold a prepare
    rfl
  have ready : Progress s 0 a.val :=
    ⟨prepared M 12 12 s, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun r j _ => congrFun (congrFun same r) j⟩
  have advance (g : Nat) (s₁ : State Word) (live : g < 8) (data : Progress s g s₁) :
      ∃ t₁, Trace (model M) limits (workCode 12 12)
        (s₁.setReg "r75_group" .nat [] (fun _ => g)) t₁ ∧ Progress s (g + 1) t₁ := by
    let t₁ := work M 12 12 s₁ g data.axes
    have ran : Trace (model M) limits (workCode 12 12)
        (s₁.setReg "r75_group" .nat [] (fun _ => g)) t₁.val :=
      ⟨t₁.property, work_safe M 12 12 s₁ g data.axes
        (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    refine ⟨t₁.val, ran, keep_axes M 12 12 s₁ g data.axes, ?_, ?_⟩
    · intro h inside
      by_cases previous : h < g
      · have outside (i : TileIndex [12,12]) : h * 144 ≠ address g i := by
          unfold address
          omega
        exact (frame M s₁ g data.axes "candidate_vbmm_4" _
          (Or.inr outside)).trans (data.reads h previous)
      · have current : h = g := by omega
        rw [current]
        have q : QueryOrigin s₁ :=
          keep_packed data.frame (by decide : ("candidate_vto_copy_29" : RegionName) ≠ "candidate_vbmm_4") left
        have k : KeyOrigin s₁ :=
          keep_packed data.frame (by decide : ("candidate_vto_copy_30" : RegionName) ≠ "candidate_vbmm_4") right
        exact score M s₁ 12 12 ⟨g,live⟩ data.axes (by decide) (by decide) (by decide) q k
    · intro r j outside
      exact (frame M s₁ g data.axes r j (Or.inl outside)).trans (data.frame r j outside)
  obtain ⟨t, loop, safe, observed⟩ :=
    local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits
      "r75_group" (workCode 12 12) 8 (Progress s) advance 0 (by decide) a.val ready
  have ran := pin (initial.concat (Trace.rangeStmt loop safe)) (partition 12 12).symm
  exact ⟨t, pin ran exact_source, fun g => observed.reads g.val g.isLt, observed.frame⟩

#axiomsClean score_at
#axiomsClean execute_words

end At391

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice363

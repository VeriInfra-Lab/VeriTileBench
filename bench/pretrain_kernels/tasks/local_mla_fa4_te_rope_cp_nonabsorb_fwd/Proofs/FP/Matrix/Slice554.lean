import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice554

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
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


namespace At554

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_10  : RegionName := "candidate_vbmm_10"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_10 := port_candidate_vbmm_10
  triton {
    r107_row = tl.arange($(rows))
    r107_col = tl.arange($(cols))
    r107_lane = tl.arange($(256))
    for r107_group in range($(1)) {
      r107_left = tl.load($(port_candidate_vindex_2) + ((((((r107_row[:, None] * $(256)) + r107_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r107_row[:, None] * $(256)) + r107_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r107_right = tl.load($(port_candidate_vto_copy_5) + ((((((r107_lane[:, None] * $(1024)) + r107_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r107_lane[:, None] * $(1024)) + r107_col[None, :]) % $(128)) * $(256)) + ((((r107_lane[:, None] * $(1024)) + r107_col[None, :]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r107_value = tl.dot(r107_left, r107_right)
      r107_value = r107_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_10) + ((r107_group * $(131072)) + (r107_row[:, None] * $(1024)) + r107_col[None, :]), r107_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 554 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r107_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r107_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r107_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r107_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r107_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_10)) :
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
    ∃ t, Trace (model M) limits (slice body 554 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r107_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At554

namespace At558

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_11  : RegionName := "candidate_vbmm_11"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_11 := port_candidate_vbmm_11
  triton {
    r108_row = tl.arange($(rows))
    r108_col = tl.arange($(cols))
    r108_lane = tl.arange($(256))
    for r108_group in range($(1)) {
      r108_left = tl.load($(port_candidate_vindex_2) + ((((((r108_row[:, None] * $(256)) + r108_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r108_row[:, None] * $(256)) + r108_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r108_right = tl.load($(port_candidate_vto_copy_5) + ((((((r108_lane[:, None] * $(1024)) + r108_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r108_lane[:, None] * $(1024)) + r108_col[None, :]) % $(128)) * $(256)) + ((((r108_lane[:, None] * $(1024)) + r108_col[None, :]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r108_value = tl.dot(r108_left, r108_right)
      r108_value = r108_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_11) + ((r108_group * $(131072)) + (r108_row[:, None] * $(1024)) + r108_col[None, :]), r108_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 558 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r108_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r108_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r108_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r108_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r108_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_11)) :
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
    ∃ t, Trace (model M) limits (slice body 558 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r108_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At558

namespace At582

private def port_candidate_vto_copy_38  : RegionName := "candidate_vto_copy_38"
private def port_candidate_vto_copy_39  : RegionName := "candidate_vto_copy_39"
private def port_candidate_vbmm_12  : RegionName := "candidate_vbmm_12"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_38 := port_candidate_vto_copy_38
  let port_candidate_vto_copy_39 := port_candidate_vto_copy_39
  let port_candidate_vbmm_12 := port_candidate_vbmm_12
  triton {
    r113_row = tl.arange($(rows))
    r113_col = tl.arange($(cols))
    r113_lane = tl.arange($(192))
    for r113_group in range($(8)) {
      r113_left = tl.load($(port_candidate_vto_copy_38) + (((((((r113_group % $(8)) * $(2304)) + (r113_row[:, None] * $(192)) + r113_lane[None, :]) / $(2304)) % $(8)) * $(2304)) + ((((((r113_group % $(8)) * $(2304)) + (r113_row[:, None] * $(192)) + r113_lane[None, :]) / $(192)) % $(12)) * $(192)) + ((((r113_group % $(8)) * $(2304)) + (r113_row[:, None] * $(192)) + r113_lane[None, :]) % $(192))), dtype=tl.float32)
      r113_right = tl.load($(port_candidate_vto_copy_39) + (((((((r113_group % $(8)) * $(9216)) + (r113_lane[:, None] * $(48)) + r113_col[None, :]) / $(9216)) % $(8)) * $(9216)) + (((((r113_group % $(8)) * $(9216)) + (r113_lane[:, None] * $(48)) + r113_col[None, :]) % $(48)) * $(192)) + (((((r113_group % $(8)) * $(9216)) + (r113_lane[:, None] * $(48)) + r113_col[None, :]) / $(48)) % $(192))), dtype=tl.float32)
      r113_value = tl.dot(r113_left, r113_right)
      r113_value = r113_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_12) + ((r113_group * $(576)) + (r113_row[:, None] * $(48)) + r113_col[None, :]), r113_value)
    }
  }

private theorem exact_source  : (code 12 48).surfaceBody = slice body 582 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r113_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r113_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r113_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r113_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r113_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 48) (groupFits : group < 8)
    (in0 : 18432 ≤ limits (port_candidate_vto_copy_38)) (in1 : 73728 ≤ limits (port_candidate_vto_copy_39)) (out : 4608 ≤ limits (port_candidate_vbmm_12)) :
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
    ∃ t, Trace (model M) limits (slice body 582 4) s t := by
  let p := prepare M 12 48 s
  have initial : Trace (model M) limits (axesCode 12 48) s p.val :=
    ⟨p.property, prepare_safe M 12 48 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 48 u) :
      ∃ t, Trace (model M) limits (workCode 12 48) (seed g u) t ∧ Axes 12 48 t := by
    let t := work M 12 48 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 48 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 12 48 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r113_group"
    (workCode 12 48) 8 (fun _ u => Axes 12 48 u) advance 0 (by decide) p.val
    (prepared M 12 48 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 48).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At582

namespace At624

private def port_candidate_vto_copy_40  : RegionName := "candidate_vto_copy_40"
private def port_candidate_vbmm_11  : RegionName := "candidate_vbmm_11"
private def port_candidate_vbmm_13  : RegionName := "candidate_vbmm_13"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_40 := port_candidate_vto_copy_40
  let port_candidate_vbmm_11 := port_candidate_vbmm_11
  let port_candidate_vbmm_13 := port_candidate_vbmm_13
  triton {
    r121_row = tl.arange($(rows))
    r121_col = tl.arange($(cols))
    r121_lane = tl.arange($(48))
    for r121_group in range($(8)) {
      r121_left = tl.load($(port_candidate_vto_copy_40) + (((((((r121_group % $(8)) * $(576)) + (r121_row[:, None] * $(48)) + r121_lane[None, :]) / $(576)) % $(8)) * $(576)) + ((((((r121_group % $(8)) * $(576)) + (r121_row[:, None] * $(48)) + r121_lane[None, :]) / $(48)) % $(12)) * $(48)) + ((((r121_group % $(8)) * $(576)) + (r121_row[:, None] * $(48)) + r121_lane[None, :]) % $(48))), dtype=tl.bfloat16)
      r121_right = tl.load($(port_candidate_vbmm_11) + (((((((r121_group % $(8)) * $(6144)) + (r121_lane[:, None] * $(128)) + r121_col[None, :]) / $(128)) % $(48)) * $(1024)) + ((((((r121_group % $(8)) * $(6144)) + (r121_lane[:, None] * $(128)) + r121_col[None, :]) / $(6144)) % $(8)) * $(128)) + ((((r121_group % $(8)) * $(6144)) + (r121_lane[:, None] * $(128)) + r121_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r121_value = tl.dot(r121_left, r121_right)
      r121_value = r121_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_13) + ((r121_group * $(1536)) + (r121_row[:, None] * $(128)) + r121_col[None, :]), r121_value)
    }
  }

private theorem exact_source  : (code 12 128).surfaceBody = slice body 624 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r121_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r121_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [48] "r121_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r121_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r121_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 128) (groupFits : group < 8)
    (in0 : 4608 ≤ limits (port_candidate_vto_copy_40)) (in1 : 131072 ≤ limits (port_candidate_vbmm_11)) (out : 12288 ≤ limits (port_candidate_vbmm_13)) :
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
    ∃ t, Trace (model M) limits (slice body 624 4) s t := by
  let p := prepare M 12 128 s
  have initial : Trace (model M) limits (axesCode 12 128) s p.val :=
    ⟨p.property, prepare_safe M 12 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 128 u) :
      ∃ t, Trace (model M) limits (workCode 12 128) (seed g u) t ∧ Axes 12 128 t := by
    let t := work M 12 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 12 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r121_group"
    (workCode 12 128) 8 (fun _ u => Axes 12 128 u) advance 0 (by decide) p.val
    (prepared M 12 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At624

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice554

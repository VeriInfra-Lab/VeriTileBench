import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice936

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


namespace At936

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_26  : RegionName := "candidate_vbmm_26"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_26 := port_candidate_vbmm_26
  triton {
    r183_row = tl.arange($(rows))
    r183_col = tl.arange($(cols))
    r183_lane = tl.arange($(256))
    for r183_group in range($(1)) {
      r183_left = tl.load($(port_candidate_vindex_2) + ((((((r183_row[:, None] * $(256)) + r183_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r183_row[:, None] * $(256)) + r183_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r183_right = tl.load($(port_candidate_vto_copy_5) + ((((((r183_lane[:, None] * $(1024)) + r183_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r183_lane[:, None] * $(1024)) + r183_col[None, :]) % $(128)) * $(256)) + ((((r183_lane[:, None] * $(1024)) + r183_col[None, :]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r183_value = tl.dot(r183_left, r183_right)
      r183_value = r183_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_26) + ((r183_group * $(131072)) + (r183_row[:, None] * $(1024)) + r183_col[None, :]), r183_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 936 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r183_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r183_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r183_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r183_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r183_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_26)) :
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
    ∃ t, Trace (model M) limits (slice body 936 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r183_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At936

namespace At940

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_27  : RegionName := "candidate_vbmm_27"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_27 := port_candidate_vbmm_27
  triton {
    r184_row = tl.arange($(rows))
    r184_col = tl.arange($(cols))
    r184_lane = tl.arange($(256))
    for r184_group in range($(1)) {
      r184_left = tl.load($(port_candidate_vindex_2) + ((((((r184_row[:, None] * $(256)) + r184_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r184_row[:, None] * $(256)) + r184_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r184_right = tl.load($(port_candidate_vto_copy_5) + ((((((r184_lane[:, None] * $(1024)) + r184_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r184_lane[:, None] * $(1024)) + r184_col[None, :]) % $(128)) * $(256)) + ((((r184_lane[:, None] * $(1024)) + r184_col[None, :]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r184_value = tl.dot(r184_left, r184_right)
      r184_value = r184_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_27) + ((r184_group * $(131072)) + (r184_row[:, None] * $(1024)) + r184_col[None, :]), r184_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 940 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r184_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r184_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r184_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r184_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r184_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_27)) :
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
    ∃ t, Trace (model M) limits (slice body 940 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r184_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At940

namespace At964

private def port_candidate_vto_copy_56  : RegionName := "candidate_vto_copy_56"
private def port_candidate_vto_copy_57  : RegionName := "candidate_vto_copy_57"
private def port_candidate_vbmm_28  : RegionName := "candidate_vbmm_28"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_56 := port_candidate_vto_copy_56
  let port_candidate_vto_copy_57 := port_candidate_vto_copy_57
  let port_candidate_vbmm_28 := port_candidate_vbmm_28
  triton {
    r189_row = tl.arange($(rows))
    r189_col = tl.arange($(cols))
    r189_lane = tl.arange($(192))
    for r189_group in range($(8)) {
      r189_left = tl.load($(port_candidate_vto_copy_56) + (((((((r189_group % $(8)) * $(2304)) + (r189_row[:, None] * $(192)) + r189_lane[None, :]) / $(2304)) % $(8)) * $(2304)) + ((((((r189_group % $(8)) * $(2304)) + (r189_row[:, None] * $(192)) + r189_lane[None, :]) / $(192)) % $(12)) * $(192)) + ((((r189_group % $(8)) * $(2304)) + (r189_row[:, None] * $(192)) + r189_lane[None, :]) % $(192))), dtype=tl.float32)
      r189_right = tl.load($(port_candidate_vto_copy_57) + (((((((r189_group % $(8)) * $(6912)) + (r189_lane[:, None] * $(36)) + r189_col[None, :]) / $(6912)) % $(8)) * $(6912)) + (((((r189_group % $(8)) * $(6912)) + (r189_lane[:, None] * $(36)) + r189_col[None, :]) % $(36)) * $(192)) + (((((r189_group % $(8)) * $(6912)) + (r189_lane[:, None] * $(36)) + r189_col[None, :]) / $(36)) % $(192))), dtype=tl.float32)
      r189_value = tl.dot(r189_left, r189_right)
      r189_value = r189_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_28) + ((r189_group * $(432)) + (r189_row[:, None] * $(36)) + r189_col[None, :]), r189_value)
    }
  }

private theorem exact_source  : (code 12 36).surfaceBody = slice body 964 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r189_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r189_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r189_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r189_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r189_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 36) (groupFits : group < 8)
    (in0 : 18432 ≤ limits (port_candidate_vto_copy_56)) (in1 : 55296 ≤ limits (port_candidate_vto_copy_57)) (out : 3456 ≤ limits (port_candidate_vbmm_28)) :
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
    ∃ t, Trace (model M) limits (slice body 964 4) s t := by
  let p := prepare M 12 36 s
  have initial : Trace (model M) limits (axesCode 12 36) s p.val :=
    ⟨p.property, prepare_safe M 12 36 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 36 u) :
      ∃ t, Trace (model M) limits (workCode 12 36) (seed g u) t ∧ Axes 12 36 t := by
    let t := work M 12 36 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 36 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 12 36 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r189_group"
    (workCode 12 36) 8 (fun _ u => Axes 12 36 u) advance 0 (by decide) p.val
    (prepared M 12 36 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 36).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At964

namespace At1006

private def port_candidate_vto_copy_58  : RegionName := "candidate_vto_copy_58"
private def port_candidate_vbmm_27  : RegionName := "candidate_vbmm_27"
private def port_candidate_vbmm_29  : RegionName := "candidate_vbmm_29"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_58 := port_candidate_vto_copy_58
  let port_candidate_vbmm_27 := port_candidate_vbmm_27
  let port_candidate_vbmm_29 := port_candidate_vbmm_29
  triton {
    r197_row = tl.arange($(rows))
    r197_col = tl.arange($(cols))
    r197_lane = tl.arange($(36))
    for r197_group in range($(8)) {
      r197_left = tl.load($(port_candidate_vto_copy_58) + (((((((r197_group % $(8)) * $(432)) + (r197_row[:, None] * $(36)) + r197_lane[None, :]) / $(432)) % $(8)) * $(432)) + ((((((r197_group % $(8)) * $(432)) + (r197_row[:, None] * $(36)) + r197_lane[None, :]) / $(36)) % $(12)) * $(36)) + ((((r197_group % $(8)) * $(432)) + (r197_row[:, None] * $(36)) + r197_lane[None, :]) % $(36))), dtype=tl.bfloat16)
      r197_right = tl.load($(port_candidate_vbmm_27) + (((((((r197_group % $(8)) * $(4608)) + (r197_lane[:, None] * $(128)) + r197_col[None, :]) / $(128)) % $(36)) * $(1024)) + ((((((r197_group % $(8)) * $(4608)) + (r197_lane[:, None] * $(128)) + r197_col[None, :]) / $(4608)) % $(8)) * $(128)) + ((((r197_group % $(8)) * $(4608)) + (r197_lane[:, None] * $(128)) + r197_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r197_value = tl.dot(r197_left, r197_right)
      r197_value = r197_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_29) + ((r197_group * $(1536)) + (r197_row[:, None] * $(128)) + r197_col[None, :]), r197_value)
    }
  }

private theorem exact_source  : (code 12 128).surfaceBody = slice body 1006 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r197_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r197_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [36] "r197_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r197_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r197_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 3456 ≤ limits (port_candidate_vto_copy_58)) (in1 : 131072 ≤ limits (port_candidate_vbmm_27)) (out : 12288 ≤ limits (port_candidate_vbmm_29)) :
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
    ∃ t, Trace (model M) limits (slice body 1006 4) s t := by
  let p := prepare M 12 128 s
  have initial : Trace (model M) limits (axesCode 12 128) s p.val :=
    ⟨p.property, prepare_safe M 12 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 128 u) :
      ∃ t, Trace (model M) limits (workCode 12 128) (seed g u) t ∧ Axes 12 128 t := by
    let t := work M 12 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 12 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r197_group"
    (workCode 12 128) 8 (fun _ u => Axes 12 128 u) advance 0 (by decide) p.val
    (prepared M 12 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At1006

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice936

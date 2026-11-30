import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice638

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


namespace At638

private def port_candidate_vto_copy_41  : RegionName := "candidate_vto_copy_41"
private def port_candidate_vto_copy_42  : RegionName := "candidate_vto_copy_42"
private def port_candidate_vbmm_14  : RegionName := "candidate_vbmm_14"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_41 := port_candidate_vto_copy_41
  let port_candidate_vto_copy_42 := port_candidate_vto_copy_42
  let port_candidate_vbmm_14 := port_candidate_vbmm_14
  triton {
    r124_row = tl.arange($(rows))
    r124_col = tl.arange($(cols))
    r124_lane = tl.arange($(192))
    for r124_group in range($(8)) {
      r124_left = tl.load($(port_candidate_vto_copy_41) + (((((((r124_group % $(8)) * $(768)) + (r124_row[:, None] * $(192)) + r124_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r124_group % $(8)) * $(768)) + (r124_row[:, None] * $(192)) + r124_lane[None, :]) / $(192)) % $(4)) * $(192)) + ((((r124_group % $(8)) * $(768)) + (r124_row[:, None] * $(192)) + r124_lane[None, :]) % $(192))), dtype=tl.float32)
      r124_right = tl.load($(port_candidate_vto_copy_42) + (((((((r124_group % $(8)) * $(3072)) + (r124_lane[:, None] * $(16)) + r124_col[None, :]) / $(3072)) % $(8)) * $(3072)) + (((((r124_group % $(8)) * $(3072)) + (r124_lane[:, None] * $(16)) + r124_col[None, :]) % $(16)) * $(192)) + (((((r124_group % $(8)) * $(3072)) + (r124_lane[:, None] * $(16)) + r124_col[None, :]) / $(16)) % $(192))), dtype=tl.float32)
      r124_value = tl.dot(r124_left, r124_right)
      r124_value = r124_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_14) + ((r124_group * $(64)) + (r124_row[:, None] * $(16)) + r124_col[None, :]), r124_value)
    }
  }

private theorem exact_source  : (code 4 16).surfaceBody = slice body 638 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r124_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r124_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r124_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r124_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r124_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 4) (colsFit : cols ≤ 16) (groupFits : group < 8)
    (in0 : 6144 ≤ limits (port_candidate_vto_copy_41)) (in1 : 24576 ≤ limits (port_candidate_vto_copy_42)) (out : 512 ≤ limits (port_candidate_vbmm_14)) :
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
    ∃ t, Trace (model M) limits (slice body 638 4) s t := by
  let p := prepare M 4 16 s
  have initial : Trace (model M) limits (axesCode 4 16) s p.val :=
    ⟨p.property, prepare_safe M 4 16 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 16 u) :
      ∃ t, Trace (model M) limits (workCode 4 16) (seed g u) t ∧ Axes 4 16 t := by
    let t := work M 4 16 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 16 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 16 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r124_group"
    (workCode 4 16) 8 (fun _ u => Axes 4 16 u) advance 0 (by decide) p.val
    (prepared M 4 16 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 16).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At638

namespace At680

private def port_candidate_vto_copy_43  : RegionName := "candidate_vto_copy_43"
private def port_candidate_vbmm_11  : RegionName := "candidate_vbmm_11"
private def port_candidate_vbmm_15  : RegionName := "candidate_vbmm_15"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_43 := port_candidate_vto_copy_43
  let port_candidate_vbmm_11 := port_candidate_vbmm_11
  let port_candidate_vbmm_15 := port_candidate_vbmm_15
  triton {
    r132_row = tl.arange($(rows))
    r132_col = tl.arange($(cols))
    r132_lane = tl.arange($(16))
    for r132_group in range($(8)) {
      r132_left = tl.load($(port_candidate_vto_copy_43) + (((((((r132_group % $(8)) * $(64)) + (r132_row[:, None] * $(16)) + r132_lane[None, :]) / $(64)) % $(8)) * $(64)) + ((((((r132_group % $(8)) * $(64)) + (r132_row[:, None] * $(16)) + r132_lane[None, :]) / $(16)) % $(4)) * $(16)) + ((((r132_group % $(8)) * $(64)) + (r132_row[:, None] * $(16)) + r132_lane[None, :]) % $(16))), dtype=tl.bfloat16)
      r132_right = tl.load($(port_candidate_vbmm_11) + (((((((r132_group % $(8)) * $(2048)) + (r132_lane[:, None] * $(128)) + r132_col[None, :]) / $(128)) % $(16)) * $(1024)) + ((((((r132_group % $(8)) * $(2048)) + (r132_lane[:, None] * $(128)) + r132_col[None, :]) / $(2048)) % $(8)) * $(128)) + ((((r132_group % $(8)) * $(2048)) + (r132_lane[:, None] * $(128)) + r132_col[None, :]) % $(128)) + $(49152)), dtype=tl.bfloat16)
      r132_value = tl.dot(r132_left, r132_right)
      r132_value = r132_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_15) + ((r132_group * $(512)) + (r132_row[:, None] * $(128)) + r132_col[None, :]), r132_value)
    }
  }

private theorem exact_source  : (code 4 128).surfaceBody = slice body 680 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r132_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r132_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [16] "r132_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r132_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r132_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 4) (colsFit : cols ≤ 128) (groupFits : group < 8)
    (in0 : 512 ≤ limits (port_candidate_vto_copy_43)) (in1 : 131072 ≤ limits (port_candidate_vbmm_11)) (out : 4096 ≤ limits (port_candidate_vbmm_15)) :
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
    ∃ t, Trace (model M) limits (slice body 680 4) s t := by
  let p := prepare M 4 128 s
  have initial : Trace (model M) limits (axesCode 4 128) s p.val :=
    ⟨p.property, prepare_safe M 4 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 128 u) :
      ∃ t, Trace (model M) limits (workCode 4 128) (seed g u) t ∧ Axes 4 128 t := by
    let t := work M 4 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r132_group"
    (workCode 4 128) 8 (fun _ u => Axes 4 128 u) advance 0 (by decide) p.val
    (prepared M 4 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At680

namespace At694

private def port_candidate_vto_copy_44  : RegionName := "candidate_vto_copy_44"
private def port_candidate_vto_copy_45  : RegionName := "candidate_vto_copy_45"
private def port_candidate_vbmm_16  : RegionName := "candidate_vbmm_16"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_44 := port_candidate_vto_copy_44
  let port_candidate_vto_copy_45 := port_candidate_vto_copy_45
  let port_candidate_vbmm_16 := port_candidate_vbmm_16
  triton {
    r135_row = tl.arange($(rows))
    r135_col = tl.arange($(cols))
    r135_lane = tl.arange($(192))
    for r135_group in range($(8)) {
      r135_left = tl.load($(port_candidate_vto_copy_44) + (((((((r135_group % $(8)) * $(3072)) + (r135_row[:, None] * $(192)) + r135_lane[None, :]) / $(3072)) % $(8)) * $(3072)) + ((((((r135_group % $(8)) * $(3072)) + (r135_row[:, None] * $(192)) + r135_lane[None, :]) / $(192)) % $(16)) * $(192)) + ((((r135_group % $(8)) * $(3072)) + (r135_row[:, None] * $(192)) + r135_lane[None, :]) % $(192))), dtype=tl.float32)
      r135_right = tl.load($(port_candidate_vto_copy_45) + (((((((r135_group % $(8)) * $(12288)) + (r135_lane[:, None] * $(64)) + r135_col[None, :]) / $(12288)) % $(8)) * $(12288)) + (((((r135_group % $(8)) * $(12288)) + (r135_lane[:, None] * $(64)) + r135_col[None, :]) % $(64)) * $(192)) + (((((r135_group % $(8)) * $(12288)) + (r135_lane[:, None] * $(64)) + r135_col[None, :]) / $(64)) % $(192))), dtype=tl.float32)
      r135_value = tl.dot(r135_left, r135_right)
      r135_value = r135_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_16) + ((r135_group * $(1024)) + (r135_row[:, None] * $(64)) + r135_col[None, :]), r135_value)
    }
  }

private theorem exact_source  : (code 16 64).surfaceBody = slice body 694 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r135_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r135_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r135_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r135_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r135_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 16) (colsFit : cols ≤ 64) (groupFits : group < 8)
    (in0 : 24576 ≤ limits (port_candidate_vto_copy_44)) (in1 : 98304 ≤ limits (port_candidate_vto_copy_45)) (out : 8192 ≤ limits (port_candidate_vbmm_16)) :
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
    ∃ t, Trace (model M) limits (slice body 694 4) s t := by
  let p := prepare M 16 64 s
  have initial : Trace (model M) limits (axesCode 16 64) s p.val :=
    ⟨p.property, prepare_safe M 16 64 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 64 u) :
      ∃ t, Trace (model M) limits (workCode 16 64) (seed g u) t ∧ Axes 16 64 t := by
    let t := work M 16 64 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 64 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 64 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r135_group"
    (workCode 16 64) 8 (fun _ u => Axes 16 64 u) advance 0 (by decide) p.val
    (prepared M 16 64 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 64).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At694

namespace At736

private def port_candidate_vto_copy_46  : RegionName := "candidate_vto_copy_46"
private def port_candidate_vbmm_11  : RegionName := "candidate_vbmm_11"
private def port_candidate_vbmm_17  : RegionName := "candidate_vbmm_17"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_46 := port_candidate_vto_copy_46
  let port_candidate_vbmm_11 := port_candidate_vbmm_11
  let port_candidate_vbmm_17 := port_candidate_vbmm_17
  triton {
    r143_row = tl.arange($(rows))
    r143_col = tl.arange($(cols))
    r143_lane = tl.arange($(64))
    for r143_group in range($(8)) {
      r143_left = tl.load($(port_candidate_vto_copy_46) + (((((((r143_group % $(8)) * $(1024)) + (r143_row[:, None] * $(64)) + r143_lane[None, :]) / $(1024)) % $(8)) * $(1024)) + ((((((r143_group % $(8)) * $(1024)) + (r143_row[:, None] * $(64)) + r143_lane[None, :]) / $(64)) % $(16)) * $(64)) + ((((r143_group % $(8)) * $(1024)) + (r143_row[:, None] * $(64)) + r143_lane[None, :]) % $(64))), dtype=tl.bfloat16)
      r143_right = tl.load($(port_candidate_vbmm_11) + (((((((r143_group % $(8)) * $(8192)) + (r143_lane[:, None] * $(128)) + r143_col[None, :]) / $(128)) % $(64)) * $(1024)) + ((((((r143_group % $(8)) * $(8192)) + (r143_lane[:, None] * $(128)) + r143_col[None, :]) / $(8192)) % $(8)) * $(128)) + ((((r143_group % $(8)) * $(8192)) + (r143_lane[:, None] * $(128)) + r143_col[None, :]) % $(128)) + $(65536)), dtype=tl.bfloat16)
      r143_value = tl.dot(r143_left, r143_right)
      r143_value = r143_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_17) + ((r143_group * $(2048)) + (r143_row[:, None] * $(128)) + r143_col[None, :]), r143_value)
    }
  }

private theorem exact_source  : (code 16 128).surfaceBody = slice body 736 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r143_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r143_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r143_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r143_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r143_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 16) (colsFit : cols ≤ 128) (groupFits : group < 8)
    (in0 : 8192 ≤ limits (port_candidate_vto_copy_46)) (in1 : 131072 ≤ limits (port_candidate_vbmm_11)) (out : 16384 ≤ limits (port_candidate_vbmm_17)) :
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
    ∃ t, Trace (model M) limits (slice body 736 4) s t := by
  let p := prepare M 16 128 s
  have initial : Trace (model M) limits (axesCode 16 128) s p.val :=
    ⟨p.property, prepare_safe M 16 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 128 u) :
      ∃ t, Trace (model M) limits (workCode 16 128) (seed g u) t ∧ Axes 16 128 t := by
    let t := work M 16 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r143_group"
    (workCode 16 128) 8 (fun _ u => Axes 16 128 u) advance 0 (by decide) p.val
    (prepared M 16 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At736

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice638

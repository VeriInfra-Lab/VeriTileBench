import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice447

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


namespace At447

private def port_candidate_vto_copy_32  : RegionName := "candidate_vto_copy_32"
private def port_candidate_vto_copy_33  : RegionName := "candidate_vto_copy_33"
private def port_candidate_vbmm_6  : RegionName := "candidate_vbmm_6"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_32 := port_candidate_vto_copy_32
  let port_candidate_vto_copy_33 := port_candidate_vto_copy_33
  let port_candidate_vbmm_6 := port_candidate_vbmm_6
  triton {
    r86_row = tl.arange($(rows))
    r86_col = tl.arange($(cols))
    r86_lane = tl.arange($(192))
    for r86_group in range($(8)) {
      r86_left = tl.load($(port_candidate_vto_copy_32) + (((((((r86_group % $(8)) * $(768)) + (r86_row[:, None] * $(192)) + r86_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r86_group % $(8)) * $(768)) + (r86_row[:, None] * $(192)) + r86_lane[None, :]) / $(192)) % $(4)) * $(192)) + ((((r86_group % $(8)) * $(768)) + (r86_row[:, None] * $(192)) + r86_lane[None, :]) % $(192))), dtype=tl.float32)
      r86_right = tl.load($(port_candidate_vto_copy_33) + (((((((r86_group % $(8)) * $(768)) + (r86_lane[:, None] * $(4)) + r86_col[None, :]) / $(768)) % $(8)) * $(768)) + (((((r86_group % $(8)) * $(768)) + (r86_lane[:, None] * $(4)) + r86_col[None, :]) % $(4)) * $(192)) + (((((r86_group % $(8)) * $(768)) + (r86_lane[:, None] * $(4)) + r86_col[None, :]) / $(4)) % $(192))), dtype=tl.float32)
      r86_value = tl.dot(r86_left, r86_right)
      r86_value = r86_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_6) + ((r86_group * $(16)) + (r86_row[:, None] * $(4)) + r86_col[None, :]), r86_value)
    }
  }

private theorem exact_source  : (code 4 4).surfaceBody = slice body 447 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r86_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r86_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r86_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r86_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r86_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 4) (colsFit : cols ≤ 4) (groupFits : group < 8)
    (in0 : 6144 ≤ limits (port_candidate_vto_copy_32)) (in1 : 6144 ≤ limits (port_candidate_vto_copy_33)) (out : 128 ≤ limits (port_candidate_vbmm_6)) :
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
    ∃ t, Trace (model M) limits (slice body 447 4) s t := by
  let p := prepare M 4 4 s
  have initial : Trace (model M) limits (axesCode 4 4) s p.val :=
    ⟨p.property, prepare_safe M 4 4 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 4 u) :
      ∃ t, Trace (model M) limits (workCode 4 4) (seed g u) t ∧ Axes 4 4 t := by
    let t := work M 4 4 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 4 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 4 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r86_group"
    (workCode 4 4) 8 (fun _ u => Axes 4 4 u) advance 0 (by decide) p.val
    (prepared M 4 4 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 4).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At447

namespace At489

private def port_candidate_vto_copy_34  : RegionName := "candidate_vto_copy_34"
private def port_candidate_vbmm_3  : RegionName := "candidate_vbmm_3"
private def port_candidate_vbmm_7  : RegionName := "candidate_vbmm_7"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_34 := port_candidate_vto_copy_34
  let port_candidate_vbmm_3 := port_candidate_vbmm_3
  let port_candidate_vbmm_7 := port_candidate_vbmm_7
  triton {
    r94_row = tl.arange($(rows))
    r94_col = tl.arange($(cols))
    r94_lane = tl.arange($(4))
    for r94_group in range($(8)) {
      r94_left = tl.load($(port_candidate_vto_copy_34) + (((((((r94_group % $(8)) * $(16)) + (r94_row[:, None] * $(4)) + r94_lane[None, :]) / $(16)) % $(8)) * $(16)) + ((((((r94_group % $(8)) * $(16)) + (r94_row[:, None] * $(4)) + r94_lane[None, :]) / $(4)) % $(4)) * $(4)) + ((((r94_group % $(8)) * $(16)) + (r94_row[:, None] * $(4)) + r94_lane[None, :]) % $(4))), dtype=tl.bfloat16)
      r94_right = tl.load($(port_candidate_vbmm_3) + (((((((r94_group % $(8)) * $(512)) + (r94_lane[:, None] * $(128)) + r94_col[None, :]) / $(128)) % $(4)) * $(1024)) + ((((((r94_group % $(8)) * $(512)) + (r94_lane[:, None] * $(128)) + r94_col[None, :]) / $(512)) % $(8)) * $(128)) + ((((r94_group % $(8)) * $(512)) + (r94_lane[:, None] * $(128)) + r94_col[None, :]) % $(128)) + $(49152)), dtype=tl.bfloat16)
      r94_value = tl.dot(r94_left, r94_right)
      r94_value = r94_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_7) + ((r94_group * $(512)) + (r94_row[:, None] * $(128)) + r94_col[None, :]), r94_value)
    }
  }

private theorem exact_source  : (code 4 128).surfaceBody = slice body 489 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r94_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r94_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [4] "r94_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r94_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r94_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 128 ≤ limits (port_candidate_vto_copy_34)) (in1 : 131072 ≤ limits (port_candidate_vbmm_3)) (out : 4096 ≤ limits (port_candidate_vbmm_7)) :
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
    ∃ t, Trace (model M) limits (slice body 489 4) s t := by
  let p := prepare M 4 128 s
  have initial : Trace (model M) limits (axesCode 4 128) s p.val :=
    ⟨p.property, prepare_safe M 4 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 128 u) :
      ∃ t, Trace (model M) limits (workCode 4 128) (seed g u) t ∧ Axes 4 128 t := by
    let t := work M 4 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r94_group"
    (workCode 4 128) 8 (fun _ u => Axes 4 128 u) advance 0 (by decide) p.val
    (prepared M 4 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At489

namespace At503

private def port_candidate_vto_copy_35  : RegionName := "candidate_vto_copy_35"
private def port_candidate_vto_copy_36  : RegionName := "candidate_vto_copy_36"
private def port_candidate_vbmm_8  : RegionName := "candidate_vbmm_8"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_35 := port_candidate_vto_copy_35
  let port_candidate_vto_copy_36 := port_candidate_vto_copy_36
  let port_candidate_vbmm_8 := port_candidate_vbmm_8
  triton {
    r97_row = tl.arange($(rows))
    r97_col = tl.arange($(cols))
    r97_lane = tl.arange($(192))
    for r97_group in range($(8)) {
      r97_left = tl.load($(port_candidate_vto_copy_35) + (((((((r97_group % $(8)) * $(3072)) + (r97_row[:, None] * $(192)) + r97_lane[None, :]) / $(3072)) % $(8)) * $(3072)) + ((((((r97_group % $(8)) * $(3072)) + (r97_row[:, None] * $(192)) + r97_lane[None, :]) / $(192)) % $(16)) * $(192)) + ((((r97_group % $(8)) * $(3072)) + (r97_row[:, None] * $(192)) + r97_lane[None, :]) % $(192))), dtype=tl.float32)
      r97_right = tl.load($(port_candidate_vto_copy_36) + (((((((r97_group % $(8)) * $(3072)) + (r97_lane[:, None] * $(16)) + r97_col[None, :]) / $(3072)) % $(8)) * $(3072)) + (((((r97_group % $(8)) * $(3072)) + (r97_lane[:, None] * $(16)) + r97_col[None, :]) % $(16)) * $(192)) + (((((r97_group % $(8)) * $(3072)) + (r97_lane[:, None] * $(16)) + r97_col[None, :]) / $(16)) % $(192))), dtype=tl.float32)
      r97_value = tl.dot(r97_left, r97_right)
      r97_value = r97_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_8) + ((r97_group * $(256)) + (r97_row[:, None] * $(16)) + r97_col[None, :]), r97_value)
    }
  }

private theorem exact_source  : (code 16 16).surfaceBody = slice body 503 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r97_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r97_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r97_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r97_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r97_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 16) (colsFit : cols ≤ 16) (groupFits : group < 8)
    (in0 : 24576 ≤ limits (port_candidate_vto_copy_35)) (in1 : 24576 ≤ limits (port_candidate_vto_copy_36)) (out : 2048 ≤ limits (port_candidate_vbmm_8)) :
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
    ∃ t, Trace (model M) limits (slice body 503 4) s t := by
  let p := prepare M 16 16 s
  have initial : Trace (model M) limits (axesCode 16 16) s p.val :=
    ⟨p.property, prepare_safe M 16 16 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 16 u) :
      ∃ t, Trace (model M) limits (workCode 16 16) (seed g u) t ∧ Axes 16 16 t := by
    let t := work M 16 16 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 16 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 16 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r97_group"
    (workCode 16 16) 8 (fun _ u => Axes 16 16 u) advance 0 (by decide) p.val
    (prepared M 16 16 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 16).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At503

namespace At545

private def port_candidate_vto_copy_37  : RegionName := "candidate_vto_copy_37"
private def port_candidate_vbmm_3  : RegionName := "candidate_vbmm_3"
private def port_candidate_vbmm_9  : RegionName := "candidate_vbmm_9"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_37 := port_candidate_vto_copy_37
  let port_candidate_vbmm_3 := port_candidate_vbmm_3
  let port_candidate_vbmm_9 := port_candidate_vbmm_9
  triton {
    r105_row = tl.arange($(rows))
    r105_col = tl.arange($(cols))
    r105_lane = tl.arange($(16))
    for r105_group in range($(8)) {
      r105_left = tl.load($(port_candidate_vto_copy_37) + (((((((r105_group % $(8)) * $(256)) + (r105_row[:, None] * $(16)) + r105_lane[None, :]) / $(256)) % $(8)) * $(256)) + ((((((r105_group % $(8)) * $(256)) + (r105_row[:, None] * $(16)) + r105_lane[None, :]) / $(16)) % $(16)) * $(16)) + ((((r105_group % $(8)) * $(256)) + (r105_row[:, None] * $(16)) + r105_lane[None, :]) % $(16))), dtype=tl.bfloat16)
      r105_right = tl.load($(port_candidate_vbmm_3) + (((((((r105_group % $(8)) * $(2048)) + (r105_lane[:, None] * $(128)) + r105_col[None, :]) / $(128)) % $(16)) * $(1024)) + ((((((r105_group % $(8)) * $(2048)) + (r105_lane[:, None] * $(128)) + r105_col[None, :]) / $(2048)) % $(8)) * $(128)) + ((((r105_group % $(8)) * $(2048)) + (r105_lane[:, None] * $(128)) + r105_col[None, :]) % $(128)) + $(65536)), dtype=tl.bfloat16)
      r105_value = tl.dot(r105_left, r105_right)
      r105_value = r105_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_9) + ((r105_group * $(2048)) + (r105_row[:, None] * $(128)) + r105_col[None, :]), r105_value)
    }
  }

private theorem exact_source  : (code 16 128).surfaceBody = slice body 545 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r105_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r105_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [16] "r105_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r105_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r105_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 2048 ≤ limits (port_candidate_vto_copy_37)) (in1 : 131072 ≤ limits (port_candidate_vbmm_3)) (out : 16384 ≤ limits (port_candidate_vbmm_9)) :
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
    ∃ t, Trace (model M) limits (slice body 545 4) s t := by
  let p := prepare M 16 128 s
  have initial : Trace (model M) limits (axesCode 16 128) s p.val :=
    ⟨p.property, prepare_safe M 16 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 128 u) :
      ∃ t, Trace (model M) limits (workCode 16 128) (seed g u) t ∧ Axes 16 128 t := by
    let t := work M 16 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r105_group"
    (workCode 16 128) 8 (fun _ u => Axes 16 128 u) advance 0 (by decide) p.val
    (prepared M 16 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At545

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice447

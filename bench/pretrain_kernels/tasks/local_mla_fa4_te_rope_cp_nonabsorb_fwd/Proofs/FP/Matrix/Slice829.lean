import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice829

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


namespace At829

private def port_candidate_vto_copy_50  : RegionName := "candidate_vto_copy_50"
private def port_candidate_vto_copy_51  : RegionName := "candidate_vto_copy_51"
private def port_candidate_vbmm_22  : RegionName := "candidate_vbmm_22"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_50 := port_candidate_vto_copy_50
  let port_candidate_vto_copy_51 := port_candidate_vto_copy_51
  let port_candidate_vbmm_22 := port_candidate_vbmm_22
  triton {
    r162_row = tl.arange($(rows))
    r162_col = tl.arange($(cols))
    r162_lane = tl.arange($(192))
    for r162_group in range($(8)) {
      r162_left = tl.load($(port_candidate_vto_copy_50) + (((((((r162_group % $(8)) * $(768)) + (r162_row[:, None] * $(192)) + r162_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r162_group % $(8)) * $(768)) + (r162_row[:, None] * $(192)) + r162_lane[None, :]) / $(192)) % $(4)) * $(192)) + ((((r162_group % $(8)) * $(768)) + (r162_row[:, None] * $(192)) + r162_lane[None, :]) % $(192))), dtype=tl.float32)
      r162_right = tl.load($(port_candidate_vto_copy_51) + (((((((r162_group % $(8)) * $(1536)) + (r162_lane[:, None] * $(8)) + r162_col[None, :]) / $(1536)) % $(8)) * $(1536)) + (((((r162_group % $(8)) * $(1536)) + (r162_lane[:, None] * $(8)) + r162_col[None, :]) % $(8)) * $(192)) + (((((r162_group % $(8)) * $(1536)) + (r162_lane[:, None] * $(8)) + r162_col[None, :]) / $(8)) % $(192))), dtype=tl.float32)
      r162_value = tl.dot(r162_left, r162_right)
      r162_value = r162_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_22) + ((r162_group * $(32)) + (r162_row[:, None] * $(8)) + r162_col[None, :]), r162_value)
    }
  }

private theorem exact_source  : (code 4 8).surfaceBody = slice body 829 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r162_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r162_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r162_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r162_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r162_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 4) (colsFit : cols ≤ 8) (groupFits : group < 8)
    (in0 : 6144 ≤ limits (port_candidate_vto_copy_50)) (in1 : 12288 ≤ limits (port_candidate_vto_copy_51)) (out : 256 ≤ limits (port_candidate_vbmm_22)) :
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
    ∃ t, Trace (model M) limits (slice body 829 4) s t := by
  let p := prepare M 4 8 s
  have initial : Trace (model M) limits (axesCode 4 8) s p.val :=
    ⟨p.property, prepare_safe M 4 8 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 8 u) :
      ∃ t, Trace (model M) limits (workCode 4 8) (seed g u) t ∧ Axes 4 8 t := by
    let t := work M 4 8 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 8 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 8 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r162_group"
    (workCode 4 8) 8 (fun _ u => Axes 4 8 u) advance 0 (by decide) p.val
    (prepared M 4 8 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 8).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At829

namespace At871

private def port_candidate_vto_copy_52  : RegionName := "candidate_vto_copy_52"
private def port_candidate_vbmm_19  : RegionName := "candidate_vbmm_19"
private def port_candidate_vbmm_23  : RegionName := "candidate_vbmm_23"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_52 := port_candidate_vto_copy_52
  let port_candidate_vbmm_19 := port_candidate_vbmm_19
  let port_candidate_vbmm_23 := port_candidate_vbmm_23
  triton {
    r170_row = tl.arange($(rows))
    r170_col = tl.arange($(cols))
    r170_lane = tl.arange($(8))
    for r170_group in range($(8)) {
      r170_left = tl.load($(port_candidate_vto_copy_52) + (((((((r170_group % $(8)) * $(32)) + (r170_row[:, None] * $(8)) + r170_lane[None, :]) / $(32)) % $(8)) * $(32)) + ((((((r170_group % $(8)) * $(32)) + (r170_row[:, None] * $(8)) + r170_lane[None, :]) / $(8)) % $(4)) * $(8)) + ((((r170_group % $(8)) * $(32)) + (r170_row[:, None] * $(8)) + r170_lane[None, :]) % $(8))), dtype=tl.bfloat16)
      r170_right = tl.load($(port_candidate_vbmm_19) + (((((((r170_group % $(8)) * $(1024)) + (r170_lane[:, None] * $(128)) + r170_col[None, :]) / $(128)) % $(8)) * $(1024)) + ((((((r170_group % $(8)) * $(1024)) + (r170_lane[:, None] * $(128)) + r170_col[None, :]) / $(1024)) % $(8)) * $(128)) + ((((r170_group % $(8)) * $(1024)) + (r170_lane[:, None] * $(128)) + r170_col[None, :]) % $(128)) + $(49152)), dtype=tl.bfloat16)
      r170_value = tl.dot(r170_left, r170_right)
      r170_value = r170_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_23) + ((r170_group * $(512)) + (r170_row[:, None] * $(128)) + r170_col[None, :]), r170_value)
    }
  }

private theorem exact_source  : (code 4 128).surfaceBody = slice body 871 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r170_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r170_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [8] "r170_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r170_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r170_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 256 ≤ limits (port_candidate_vto_copy_52)) (in1 : 131072 ≤ limits (port_candidate_vbmm_19)) (out : 4096 ≤ limits (port_candidate_vbmm_23)) :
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
    ∃ t, Trace (model M) limits (slice body 871 4) s t := by
  let p := prepare M 4 128 s
  have initial : Trace (model M) limits (axesCode 4 128) s p.val :=
    ⟨p.property, prepare_safe M 4 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 128 u) :
      ∃ t, Trace (model M) limits (workCode 4 128) (seed g u) t ∧ Axes 4 128 t := by
    let t := work M 4 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r170_group"
    (workCode 4 128) 8 (fun _ u => Axes 4 128 u) advance 0 (by decide) p.val
    (prepared M 4 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At871

namespace At885

private def port_candidate_vto_copy_53  : RegionName := "candidate_vto_copy_53"
private def port_candidate_vto_copy_54  : RegionName := "candidate_vto_copy_54"
private def port_candidate_vbmm_24  : RegionName := "candidate_vbmm_24"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_53 := port_candidate_vto_copy_53
  let port_candidate_vto_copy_54 := port_candidate_vto_copy_54
  let port_candidate_vbmm_24 := port_candidate_vbmm_24
  triton {
    r173_row = tl.arange($(rows))
    r173_col = tl.arange($(cols))
    r173_lane = tl.arange($(192))
    for r173_group in range($(8)) {
      r173_left = tl.load($(port_candidate_vto_copy_53) + (((((((r173_group % $(8)) * $(3072)) + (r173_row[:, None] * $(192)) + r173_lane[None, :]) / $(3072)) % $(8)) * $(3072)) + ((((((r173_group % $(8)) * $(3072)) + (r173_row[:, None] * $(192)) + r173_lane[None, :]) / $(192)) % $(16)) * $(192)) + ((((r173_group % $(8)) * $(3072)) + (r173_row[:, None] * $(192)) + r173_lane[None, :]) % $(192))), dtype=tl.float32)
      r173_right = tl.load($(port_candidate_vto_copy_54) + (((((((r173_group % $(8)) * $(6144)) + (r173_lane[:, None] * $(32)) + r173_col[None, :]) / $(6144)) % $(8)) * $(6144)) + (((((r173_group % $(8)) * $(6144)) + (r173_lane[:, None] * $(32)) + r173_col[None, :]) % $(32)) * $(192)) + (((((r173_group % $(8)) * $(6144)) + (r173_lane[:, None] * $(32)) + r173_col[None, :]) / $(32)) % $(192))), dtype=tl.float32)
      r173_value = tl.dot(r173_left, r173_right)
      r173_value = r173_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_24) + ((r173_group * $(512)) + (r173_row[:, None] * $(32)) + r173_col[None, :]), r173_value)
    }
  }

private theorem exact_source  : (code 16 32).surfaceBody = slice body 885 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r173_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r173_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r173_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r173_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r173_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 16) (colsFit : cols ≤ 32) (groupFits : group < 8)
    (in0 : 24576 ≤ limits (port_candidate_vto_copy_53)) (in1 : 49152 ≤ limits (port_candidate_vto_copy_54)) (out : 4096 ≤ limits (port_candidate_vbmm_24)) :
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
    ∃ t, Trace (model M) limits (slice body 885 4) s t := by
  let p := prepare M 16 32 s
  have initial : Trace (model M) limits (axesCode 16 32) s p.val :=
    ⟨p.property, prepare_safe M 16 32 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 32 u) :
      ∃ t, Trace (model M) limits (workCode 16 32) (seed g u) t ∧ Axes 16 32 t := by
    let t := work M 16 32 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 32 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 32 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r173_group"
    (workCode 16 32) 8 (fun _ u => Axes 16 32 u) advance 0 (by decide) p.val
    (prepared M 16 32 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 32).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At885

namespace At927

private def port_candidate_vto_copy_55  : RegionName := "candidate_vto_copy_55"
private def port_candidate_vbmm_19  : RegionName := "candidate_vbmm_19"
private def port_candidate_vbmm_25  : RegionName := "candidate_vbmm_25"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_55 := port_candidate_vto_copy_55
  let port_candidate_vbmm_19 := port_candidate_vbmm_19
  let port_candidate_vbmm_25 := port_candidate_vbmm_25
  triton {
    r181_row = tl.arange($(rows))
    r181_col = tl.arange($(cols))
    r181_lane = tl.arange($(32))
    for r181_group in range($(8)) {
      r181_left = tl.load($(port_candidate_vto_copy_55) + (((((((r181_group % $(8)) * $(512)) + (r181_row[:, None] * $(32)) + r181_lane[None, :]) / $(512)) % $(8)) * $(512)) + ((((((r181_group % $(8)) * $(512)) + (r181_row[:, None] * $(32)) + r181_lane[None, :]) / $(32)) % $(16)) * $(32)) + ((((r181_group % $(8)) * $(512)) + (r181_row[:, None] * $(32)) + r181_lane[None, :]) % $(32))), dtype=tl.bfloat16)
      r181_right = tl.load($(port_candidate_vbmm_19) + (((((((r181_group % $(8)) * $(4096)) + (r181_lane[:, None] * $(128)) + r181_col[None, :]) / $(128)) % $(32)) * $(1024)) + ((((((r181_group % $(8)) * $(4096)) + (r181_lane[:, None] * $(128)) + r181_col[None, :]) / $(4096)) % $(8)) * $(128)) + ((((r181_group % $(8)) * $(4096)) + (r181_lane[:, None] * $(128)) + r181_col[None, :]) % $(128)) + $(65536)), dtype=tl.bfloat16)
      r181_value = tl.dot(r181_left, r181_right)
      r181_value = r181_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_25) + ((r181_group * $(2048)) + (r181_row[:, None] * $(128)) + r181_col[None, :]), r181_value)
    }
  }

private theorem exact_source  : (code 16 128).surfaceBody = slice body 927 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r181_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r181_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [32] "r181_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r181_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r181_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 4096 ≤ limits (port_candidate_vto_copy_55)) (in1 : 131072 ≤ limits (port_candidate_vbmm_19)) (out : 16384 ≤ limits (port_candidate_vbmm_25)) :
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
    ∃ t, Trace (model M) limits (slice body 927 4) s t := by
  let p := prepare M 16 128 s
  have initial : Trace (model M) limits (axesCode 16 128) s p.val :=
    ⟨p.property, prepare_safe M 16 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 128 u) :
      ∃ t, Trace (model M) limits (workCode 16 128) (seed g u) t ∧ Axes 16 128 t := by
    let t := work M 16 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r181_group"
    (workCode 16 128) 8 (fun _ u => Axes 16 128 u) advance 0 (by decide) p.val
    (prepared M 16 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At927

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice829

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice745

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


namespace At745

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_18  : RegionName := "candidate_vbmm_18"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_18 := port_candidate_vbmm_18
  triton {
    r145_row = tl.arange($(rows))
    r145_col = tl.arange($(cols))
    r145_lane = tl.arange($(256))
    for r145_group in range($(1)) {
      r145_left = tl.load($(port_candidate_vindex_2) + ((((((r145_row[:, None] * $(256)) + r145_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r145_row[:, None] * $(256)) + r145_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r145_right = tl.load($(port_candidate_vto_copy_5) + ((((((r145_lane[:, None] * $(1024)) + r145_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r145_lane[:, None] * $(1024)) + r145_col[None, :]) % $(128)) * $(256)) + ((((r145_lane[:, None] * $(1024)) + r145_col[None, :]) / $(1024)) % $(256))), dtype=tl.bfloat16)
      r145_value = tl.dot(r145_left, r145_right)
      r145_value = r145_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_18) + ((r145_group * $(131072)) + (r145_row[:, None] * $(1024)) + r145_col[None, :]), r145_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 745 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r145_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r145_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r145_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r145_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r145_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_18)) :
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
    ∃ t, Trace (model M) limits (slice body 745 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r145_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At745

namespace At749

private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_5  : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_19  : RegionName := "candidate_vbmm_19"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5
  let port_candidate_vbmm_19 := port_candidate_vbmm_19
  triton {
    r146_row = tl.arange($(rows))
    r146_col = tl.arange($(cols))
    r146_lane = tl.arange($(256))
    for r146_group in range($(1)) {
      r146_left = tl.load($(port_candidate_vindex_2) + ((((((r146_row[:, None] * $(256)) + r146_lane[None, :]) / $(256)) % $(128)) * $(320)) + (((r146_row[:, None] * $(256)) + r146_lane[None, :]) % $(256))), dtype=tl.bfloat16)
      r146_right = tl.load($(port_candidate_vto_copy_5) + ((((((r146_lane[:, None] * $(1024)) + r146_col[None, :]) / $(128)) % $(8)) * $(65536)) + ((((r146_lane[:, None] * $(1024)) + r146_col[None, :]) % $(128)) * $(256)) + ((((r146_lane[:, None] * $(1024)) + r146_col[None, :]) / $(1024)) % $(256)) + $(32768)), dtype=tl.bfloat16)
      r146_value = tl.dot(r146_left, r146_right)
      r146_value = r146_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_19) + ((r146_group * $(131072)) + (r146_row[:, None] * $(1024)) + r146_col[None, :]), r146_value)
    }
  }

private theorem exact_source  : (code 128 1024).surfaceBody = slice body 749 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r146_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r146_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [256] "r146_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r146_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r146_group" (.constNat 0) (.constNat 1) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 40960 ≤ limits (port_candidate_vindex_2)) (in1 : 524288 ≤ limits (port_candidate_vto_copy_5)) (out : 131072 ≤ limits (port_candidate_vbmm_19)) :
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
    ∃ t, Trace (model M) limits (slice body 749 4) s t := by
  let p := prepare M 128 1024 s
  have initial : Trace (model M) limits (axesCode 128 1024) s p.val :=
    ⟨p.property, prepare_safe M 128 1024 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 1) (h : Axes 128 1024 u) :
      ∃ t, Trace (model M) limits (workCode 128 1024) (seed g u) t ∧ Axes 128 1024 t := by
    let t := work M 128 1024 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 128 1024 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 128 1024 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r146_group"
    (workCode 128 1024) 1 (fun _ u => Axes 128 1024 u) advance 0 (by decide) p.val
    (prepared M 128 1024 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 128 1024).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At749

namespace At773

private def port_candidate_vto_copy_47  : RegionName := "candidate_vto_copy_47"
private def port_candidate_vto_copy_48  : RegionName := "candidate_vto_copy_48"
private def port_candidate_vbmm_20  : RegionName := "candidate_vbmm_20"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_47 := port_candidate_vto_copy_47
  let port_candidate_vto_copy_48 := port_candidate_vto_copy_48
  let port_candidate_vbmm_20 := port_candidate_vbmm_20
  triton {
    r151_row = tl.arange($(rows))
    r151_col = tl.arange($(cols))
    r151_lane = tl.arange($(192))
    for r151_group in range($(8)) {
      r151_left = tl.load($(port_candidate_vto_copy_47) + (((((((r151_group % $(8)) * $(2304)) + (r151_row[:, None] * $(192)) + r151_lane[None, :]) / $(2304)) % $(8)) * $(2304)) + ((((((r151_group % $(8)) * $(2304)) + (r151_row[:, None] * $(192)) + r151_lane[None, :]) / $(192)) % $(12)) * $(192)) + ((((r151_group % $(8)) * $(2304)) + (r151_row[:, None] * $(192)) + r151_lane[None, :]) % $(192))), dtype=tl.float32)
      r151_right = tl.load($(port_candidate_vto_copy_48) + (((((((r151_group % $(8)) * $(4608)) + (r151_lane[:, None] * $(24)) + r151_col[None, :]) / $(4608)) % $(8)) * $(4608)) + (((((r151_group % $(8)) * $(4608)) + (r151_lane[:, None] * $(24)) + r151_col[None, :]) % $(24)) * $(192)) + (((((r151_group % $(8)) * $(4608)) + (r151_lane[:, None] * $(24)) + r151_col[None, :]) / $(24)) % $(192))), dtype=tl.float32)
      r151_value = tl.dot(r151_left, r151_right)
      r151_value = r151_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_20) + ((r151_group * $(288)) + (r151_row[:, None] * $(24)) + r151_col[None, :]), r151_value)
    }
  }

private theorem exact_source  : (code 12 24).surfaceBody = slice body 773 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r151_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r151_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r151_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r151_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r151_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 24) (groupFits : group < 8)
    (in0 : 18432 ≤ limits (port_candidate_vto_copy_47)) (in1 : 36864 ≤ limits (port_candidate_vto_copy_48)) (out : 2304 ≤ limits (port_candidate_vbmm_20)) :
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
    ∃ t, Trace (model M) limits (slice body 773 4) s t := by
  let p := prepare M 12 24 s
  have initial : Trace (model M) limits (axesCode 12 24) s p.val :=
    ⟨p.property, prepare_safe M 12 24 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 24 u) :
      ∃ t, Trace (model M) limits (workCode 12 24) (seed g u) t ∧ Axes 12 24 t := by
    let t := work M 12 24 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 24 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 12 24 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r151_group"
    (workCode 12 24) 8 (fun _ u => Axes 12 24 u) advance 0 (by decide) p.val
    (prepared M 12 24 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 24).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At773

namespace At815

private def port_candidate_vto_copy_49  : RegionName := "candidate_vto_copy_49"
private def port_candidate_vbmm_19  : RegionName := "candidate_vbmm_19"
private def port_candidate_vbmm_21  : RegionName := "candidate_vbmm_21"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_49 := port_candidate_vto_copy_49
  let port_candidate_vbmm_19 := port_candidate_vbmm_19
  let port_candidate_vbmm_21 := port_candidate_vbmm_21
  triton {
    r159_row = tl.arange($(rows))
    r159_col = tl.arange($(cols))
    r159_lane = tl.arange($(24))
    for r159_group in range($(8)) {
      r159_left = tl.load($(port_candidate_vto_copy_49) + (((((((r159_group % $(8)) * $(288)) + (r159_row[:, None] * $(24)) + r159_lane[None, :]) / $(288)) % $(8)) * $(288)) + ((((((r159_group % $(8)) * $(288)) + (r159_row[:, None] * $(24)) + r159_lane[None, :]) / $(24)) % $(12)) * $(24)) + ((((r159_group % $(8)) * $(288)) + (r159_row[:, None] * $(24)) + r159_lane[None, :]) % $(24))), dtype=tl.bfloat16)
      r159_right = tl.load($(port_candidate_vbmm_19) + (((((((r159_group % $(8)) * $(3072)) + (r159_lane[:, None] * $(128)) + r159_col[None, :]) / $(128)) % $(24)) * $(1024)) + ((((((r159_group % $(8)) * $(3072)) + (r159_lane[:, None] * $(128)) + r159_col[None, :]) / $(3072)) % $(8)) * $(128)) + ((((r159_group % $(8)) * $(3072)) + (r159_lane[:, None] * $(128)) + r159_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r159_value = tl.dot(r159_left, r159_right)
      r159_value = r159_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_21) + ((r159_group * $(1536)) + (r159_row[:, None] * $(128)) + r159_col[None, :]), r159_value)
    }
  }

private theorem exact_source  : (code 12 128).surfaceBody = slice body 815 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r159_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r159_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [24] "r159_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r159_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r159_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 2304 ≤ limits (port_candidate_vto_copy_49)) (in1 : 131072 ≤ limits (port_candidate_vbmm_19)) (out : 12288 ≤ limits (port_candidate_vbmm_21)) :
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
    ∃ t, Trace (model M) limits (slice body 815 4) s t := by
  let p := prepare M 12 128 s
  have initial : Trace (model M) limits (axesCode 12 128) s p.val :=
    ⟨p.property, prepare_safe M 12 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 128 u) :
      ∃ t, Trace (model M) limits (workCode 12 128) (seed g u) t ∧ Axes 12 128 t := by
    let t := work M 12 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 12 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r159_group"
    (workCode 12 128) 8 (fun _ u => Axes 12 128 u) advance 0 (by decide) p.val
    (prepared M 12 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At815

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice745

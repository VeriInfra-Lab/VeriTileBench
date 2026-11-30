import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1145

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body)
open BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices List.finRange
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values


namespace At1145

private def port_candidate_vcat_8 (reuse : Bool) : RegionName := if reuse then "candidate_vcat_10" else "candidate_vcat_8"
private def port_candidate_vto_copy_5 (reuse : Bool) : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_16 (reuse : Bool) : RegionName := "candidate_vbmm_16"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vcat_8 := port_candidate_vcat_8 reuse
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5 reuse
  let port_candidate_vbmm_16 := port_candidate_vbmm_16 reuse
  triton {
    r212_row = tl.arange($(rows))
    r212_col = tl.arange($(cols))
    r212_lane = tl.arange($(512))
    for r212_group in range($(8)) {
      r212_left = tl.load($(port_candidate_vcat_8) + (((((((r212_group % $(8)) * $(16384)) + (r212_row[:, None] * $(512)) + r212_lane[None, :]) / $(512)) % $(32)) * $(4096)) + ((((((r212_group % $(8)) * $(16384)) + (r212_row[:, None] * $(512)) + r212_lane[None, :]) / $(16384)) % $(8)) * $(512)) + ((((r212_group % $(8)) * $(16384)) + (r212_row[:, None] * $(512)) + r212_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r212_right = tl.load($(port_candidate_vto_copy_5) + (((((((r212_group % $(8)) * $(65536)) + (r212_lane[:, None] * $(128)) + r212_col[None, :]) / $(65536)) % $(8)) * $(131072)) + (((((r212_group % $(8)) * $(65536)) + (r212_lane[:, None] * $(128)) + r212_col[None, :]) % $(128)) * $(512)) + (((((r212_group % $(8)) * $(65536)) + (r212_lane[:, None] * $(128)) + r212_col[None, :]) / $(128)) % $(512)) + $(65536)), dtype=tl.bfloat16)
      r212_value = tl.dot(r212_left, r212_right)
      r212_value = r212_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_16) + ((r212_group * $(4096)) + (r212_row[:, None] * $(128)) + r212_col[None, :]), r212_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 32 128 reuse).surfaceBody = slice (body reuse) 1145 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r212_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r212_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r212_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols reuse) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Axes rows cols (prepare M rows cols reuse s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Safety.traceSafeList (model M) (limits reuse) (axesCode rows cols reuse) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r212_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r212_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

def work (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols reuse) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 128) (groupFits : group < 8)
    (in0 : 131072 ≤ limits reuse (port_candidate_vcat_8 reuse)) (in1 : 1048576 ≤ limits reuse (port_candidate_vto_copy_5 reuse)) (out : 32768 ≤ limits reuse (port_candidate_vbmm_16 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (workCode rows cols reuse) (seed group s) := by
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

private theorem keep_axes (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols reuse s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1145 4) s t := by
  let p := prepare M 32 128 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 128 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 128 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 128 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 32 128 reuse) (seed g u) t ∧ Axes 32 128 t := by
    let t := work M 32 128 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 128 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 32 128 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r212_group"
    (workCode 32 128 reuse) 8 (fun _ u => Axes 32 128 u) advance 0 (by decide) p.val
    (prepared M 32 128 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 128 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At1145

namespace At1149

private def port_candidate_vmm_1 (reuse : Bool) : RegionName := "candidate_vmm_1"
private def port_candidate_vto_copy_5 (reuse : Bool) : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_17 (reuse : Bool) : RegionName := "candidate_vbmm_17"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1 reuse
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5 reuse
  let port_candidate_vbmm_17 := port_candidate_vbmm_17 reuse
  triton {
    r213_row = tl.arange($(rows))
    r213_col = tl.arange($(cols))
    r213_lane = tl.arange($(128))
    for r213_group in range($(8)) {
      r213_left = tl.load($(port_candidate_vmm_1) + (((((((r213_group % $(8)) * $(4096)) + (r213_row[:, None] * $(128)) + r213_lane[None, :]) / $(128)) % $(32)) * $(1536)) + ((((((r213_group % $(8)) * $(4096)) + (r213_row[:, None] * $(128)) + r213_lane[None, :]) / $(4096)) % $(8)) * $(192)) + ((((r213_group % $(8)) * $(4096)) + (r213_row[:, None] * $(128)) + r213_lane[None, :]) % $(128)) + $(147456)), dtype=tl.bfloat16)
      r213_right = tl.load($(port_candidate_vto_copy_5) + (((((((r213_group % $(8)) * $(65536)) + (r213_lane[:, None] * $(512)) + r213_col[None, :]) / $(65536)) % $(8)) * $(131072)) + ((((((r213_group % $(8)) * $(65536)) + (r213_lane[:, None] * $(512)) + r213_col[None, :]) / $(512)) % $(128)) * $(512)) + ((((r213_group % $(8)) * $(65536)) + (r213_lane[:, None] * $(512)) + r213_col[None, :]) % $(512))), dtype=tl.bfloat16)
      r213_value = tl.dot(r213_left, r213_right)
      r213_value = r213_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_17) + ((r213_group * $(16384)) + (r213_row[:, None] * $(512)) + r213_col[None, :]), r213_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 32 512 reuse).surfaceBody = slice (body reuse) 1149 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r213_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r213_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [128] "r213_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols reuse) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Axes rows cols (prepare M rows cols reuse s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Safety.traceSafeList (model M) (limits reuse) (axesCode rows cols reuse) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r213_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r213_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

def work (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols reuse) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 512) (groupFits : group < 8)
    (in0 : 196608 ≤ limits reuse (port_candidate_vmm_1 reuse)) (in1 : 1048576 ≤ limits reuse (port_candidate_vto_copy_5 reuse)) (out : 131072 ≤ limits reuse (port_candidate_vbmm_17 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (workCode rows cols reuse) (seed group s) := by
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

private theorem keep_axes (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols reuse s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1149 4) s t := by
  let p := prepare M 32 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 512 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 512 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 32 512 reuse) (seed g u) t ∧ Axes 32 512 t := by
    let t := work M 32 512 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 512 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 32 512 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r213_group"
    (workCode 32 512 reuse) 8 (fun _ u => Axes 32 512 u) advance 0 (by decide) p.val
    (prepared M 32 512 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 512 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At1149

namespace At1163

private def port_candidate_vto_copy_74 (reuse : Bool) : RegionName := "candidate_vto_copy_74"
private def port_candidate_vto_copy_75 (reuse : Bool) : RegionName := "candidate_vto_copy_75"
private def port_candidate_vbmm_18 (reuse : Bool) : RegionName := "candidate_vbmm_18"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_74 := port_candidate_vto_copy_74 reuse
  let port_candidate_vto_copy_75 := port_candidate_vto_copy_75 reuse
  let port_candidate_vbmm_18 := port_candidate_vbmm_18 reuse
  triton {
    r216_row = tl.arange($(rows))
    r216_col = tl.arange($(cols))
    r216_lane = tl.arange($(64))
    for r216_group in range($(8)) {
      r216_left = tl.load($(port_candidate_vto_copy_74) + (((((((r216_group % $(8)) * $(768)) + (r216_row[:, None] * $(64)) + r216_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r216_group % $(8)) * $(768)) + (r216_row[:, None] * $(64)) + r216_lane[None, :]) / $(64)) % $(12)) * $(64)) + ((((r216_group % $(8)) * $(768)) + (r216_row[:, None] * $(64)) + r216_lane[None, :]) % $(64))), dtype=tl.float32)
      r216_right = tl.load($(port_candidate_vto_copy_75) + ((((((r216_group % $(8)) * $(2304)) + (r216_lane[:, None] * $(36)) + r216_col[None, :]) % $(36)) * $(64)) + (((((r216_group % $(8)) * $(2304)) + (r216_lane[:, None] * $(36)) + r216_col[None, :]) / $(36)) % $(64))), dtype=tl.float32)
      r216_value = tl.dot(r216_left, r216_right)
      r216_value = r216_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_18) + ((r216_group * $(432)) + (r216_row[:, None] * $(36)) + r216_col[None, :]), r216_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 12 36 reuse).surfaceBody = slice (body reuse) 1163 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r216_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r216_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r216_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols reuse) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Axes rows cols (prepare M rows cols reuse s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Safety.traceSafeList (model M) (limits reuse) (axesCode rows cols reuse) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r216_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r216_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

def work (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols reuse) (seed group s) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) (group : Nat) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 36) (groupFits : group < 8)
    (in0 : 6144 ≤ limits reuse (port_candidate_vto_copy_74 reuse)) (in1 : 2304 ≤ limits reuse (port_candidate_vto_copy_75 reuse)) (out : 3456 ≤ limits reuse (port_candidate_vbmm_18 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (workCode rows cols reuse) (seed group s) := by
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

private theorem keep_axes (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work M rows cols reuse s g axes).val := by
  constructor <;> simp [work, State.setReg, State.scatter_regs, axes.row, axes.col, axes.reduction]

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1163 4) s t := by
  let p := prepare M 12 36 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 12 36 reuse) s p.val :=
    ⟨p.property, prepare_safe M 12 36 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 36 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 12 36 reuse) (seed g u) t ∧ Axes 12 36 t := by
    let t := work M 12 36 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 36 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 12 36 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r216_group"
    (workCode 12 36 reuse) 8 (fun _ u => Axes 12 36 u) advance 0 (by decide) p.val
    (prepared M 12 36 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 36 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At1163

namespace At1177

private def port_candidate_vto_copy_76 (reuse : Bool) : RegionName := "candidate_vto_copy_76"
private def port_candidate_vto_copy_77 (reuse : Bool) : RegionName := "candidate_vto_copy_77"
private def port_candidate_vmm_21 (reuse : Bool) : RegionName := "candidate_vmm_21"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_76 := port_candidate_vto_copy_76 reuse
  let port_candidate_vto_copy_77 := port_candidate_vto_copy_77 reuse
  let port_candidate_vmm_21 := port_candidate_vmm_21 reuse
  triton {
    r219_row = tl.arange($(rows))
    r219_col = tl.arange($(cols))
    r219_lane = tl.arange($(512))
    r219_left = tl.load($(port_candidate_vto_copy_76) + ((((((r219_row[:, None] * $(512)) + r219_lane[None, :]) / $(6144)) % $(8)) * $(6144)) + (((((r219_row[:, None] * $(512)) + r219_lane[None, :]) / $(512)) % $(12)) * $(512)) + (((r219_row[:, None] * $(512)) + r219_lane[None, :]) % $(512))), dtype=tl.float32)
    r219_right = tl.load($(port_candidate_vto_copy_77) + (((((r219_lane[:, None] * $(36)) + r219_col[None, :]) % $(36)) * $(512)) + ((((r219_lane[:, None] * $(36)) + r219_col[None, :]) / $(36)) % $(512))), dtype=tl.float32)
    r219_value = tl.dot(r219_left, r219_right)
    r219_value = r219_value.to(tl.float32)
    tl.store($(port_candidate_vmm_21) + ((r219_row[:, None] * $(36)) + r219_col[None, :]), r219_value)
  }

private theorem exact_source (reuse : Bool) : (code 96 36 reuse).surfaceBody = slice (body reuse) 1177 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r219_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r219_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r219_lane" = some (fun i => i.1.val)

private def prepare (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (axesCode rows cols reuse) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Axes rows cols (prepare M rows cols reuse s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) :
    Safety.traceSafeList (model M) (limits reuse) (axesCode rows cols reuse) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++ workCode rows cols reuse := by
  exact (List.take_append_drop 3 _).symm

def work (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols reuse) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat) (reuse : Bool) (s : State Word) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 96) (colsFit : cols ≤ 36) 
    (in0 : 49152 ≤ limits reuse (port_candidate_vto_copy_76 reuse)) (in1 : 18432 ≤ limits reuse (port_candidate_vto_copy_77 reuse)) (out : 3456 ≤ limits reuse (port_candidate_vmm_21 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (workCode rows cols reuse) s := by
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

attribute [local irreducible] prepare work in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1177 8) s t := by
  let p := prepare M 96 36 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 96 36 reuse) s p.val :=
    ⟨p.property, prepare_safe M 96 36 reuse s⟩
  have ready := prepared M 96 36 reuse s
  let t := work M 96 36 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 96 36 reuse) p.val t.val :=
    ⟨t.property, work_safe M 96 36 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 96 36 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At1177

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1145

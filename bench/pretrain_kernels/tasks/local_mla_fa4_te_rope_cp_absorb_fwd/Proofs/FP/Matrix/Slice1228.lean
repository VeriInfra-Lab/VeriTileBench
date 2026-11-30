import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1228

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


namespace At1228

private def port_candidate_vto_copy_78 (reuse : Bool) : RegionName := "candidate_vto_copy_78"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_22 (reuse : Bool) : RegionName := "candidate_vmm_22"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_78 := port_candidate_vto_copy_78 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_22 := port_candidate_vmm_22 reuse
  triton {
    r228_row = tl.arange($(rows))
    r228_col = tl.arange($(cols))
    r228_lane = tl.arange($(36))
    r228_left = tl.load($(port_candidate_vto_copy_78) + ((((((r228_row[:, None] * $(36)) + r228_lane[None, :]) / $(432)) % $(8)) * $(432)) + (((((r228_row[:, None] * $(36)) + r228_lane[None, :]) / $(36)) % $(12)) * $(36)) + (((r228_row[:, None] * $(36)) + r228_lane[None, :]) % $(36))), dtype=tl.bfloat16)
    r228_right = tl.load($(port_candidate_vindex_2) + ((((((r228_lane[:, None] * $(512)) + r228_col[None, :]) / $(512)) % $(36)) * $(576)) + (((r228_lane[:, None] * $(512)) + r228_col[None, :]) % $(512))), dtype=tl.bfloat16)
    r228_value = tl.dot(r228_left, r228_right)
    r228_value = r228_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_22) + ((r228_row[:, None] * $(512)) + r228_col[None, :]), r228_value)
  }

private theorem exact_source (reuse : Bool) : (code 96 512 reuse).surfaceBody = slice (body reuse) 1228 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r228_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r228_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [36] "r228_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 96) (colsFit : cols ≤ 512) 
    (in0 : 3456 ≤ limits reuse (port_candidate_vto_copy_78 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 49152 ≤ limits reuse (port_candidate_vmm_22 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1228 8) s t := by
  let p := prepare M 96 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 96 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 96 512 reuse s⟩
  have ready := prepared M 96 512 reuse s
  let t := work M 96 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 96 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 96 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 96 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At1228

namespace At1246

private def port_candidate_vto_copy_79 (reuse : Bool) : RegionName := "candidate_vto_copy_79"
private def port_candidate_vto_copy_80 (reuse : Bool) : RegionName := "candidate_vto_copy_80"
private def port_candidate_vbmm_19 (reuse : Bool) : RegionName := "candidate_vbmm_19"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_79 := port_candidate_vto_copy_79 reuse
  let port_candidate_vto_copy_80 := port_candidate_vto_copy_80 reuse
  let port_candidate_vbmm_19 := port_candidate_vbmm_19 reuse
  triton {
    r231_row = tl.arange($(rows))
    r231_col = tl.arange($(cols))
    r231_lane = tl.arange($(64))
    for r231_group in range($(8)) {
      r231_left = tl.load($(port_candidate_vto_copy_79) + (((((((r231_group % $(8)) * $(256)) + (r231_row[:, None] * $(64)) + r231_lane[None, :]) / $(256)) % $(8)) * $(256)) + ((((((r231_group % $(8)) * $(256)) + (r231_row[:, None] * $(64)) + r231_lane[None, :]) / $(64)) % $(4)) * $(64)) + ((((r231_group % $(8)) * $(256)) + (r231_row[:, None] * $(64)) + r231_lane[None, :]) % $(64))), dtype=tl.float32)
      r231_right = tl.load($(port_candidate_vto_copy_80) + ((((((r231_group % $(8)) * $(768)) + (r231_lane[:, None] * $(12)) + r231_col[None, :]) % $(12)) * $(64)) + (((((r231_group % $(8)) * $(768)) + (r231_lane[:, None] * $(12)) + r231_col[None, :]) / $(12)) % $(64))), dtype=tl.float32)
      r231_value = tl.dot(r231_left, r231_right)
      r231_value = r231_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_19) + ((r231_group * $(48)) + (r231_row[:, None] * $(12)) + r231_col[None, :]), r231_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 4 12 reuse).surfaceBody = slice (body reuse) 1246 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r231_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r231_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r231_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r231_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r231_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 4) (colsFit : cols ≤ 12) (groupFits : group < 8)
    (in0 : 2048 ≤ limits reuse (port_candidate_vto_copy_79 reuse)) (in1 : 768 ≤ limits reuse (port_candidate_vto_copy_80 reuse)) (out : 384 ≤ limits reuse (port_candidate_vbmm_19 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1246 4) s t := by
  let p := prepare M 4 12 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 4 12 reuse) s p.val :=
    ⟨p.property, prepare_safe M 4 12 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 12 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 4 12 reuse) (seed g u) t ∧ Axes 4 12 t := by
    let t := work M 4 12 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 12 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 4 12 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r231_group"
    (workCode 4 12 reuse) 8 (fun _ u => Axes 4 12 u) advance 0 (by decide) p.val
    (prepared M 4 12 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 12 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At1246

namespace At1260

private def port_candidate_vto_copy_81 (reuse : Bool) : RegionName := "candidate_vto_copy_81"
private def port_candidate_vto_copy_82 (reuse : Bool) : RegionName := "candidate_vto_copy_82"
private def port_candidate_vmm_23 (reuse : Bool) : RegionName := "candidate_vmm_23"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_81 := port_candidate_vto_copy_81 reuse
  let port_candidate_vto_copy_82 := port_candidate_vto_copy_82 reuse
  let port_candidate_vmm_23 := port_candidate_vmm_23 reuse
  triton {
    r234_row = tl.arange($(rows))
    r234_col = tl.arange($(cols))
    r234_lane = tl.arange($(512))
    r234_left = tl.load($(port_candidate_vto_copy_81) + ((((((r234_row[:, None] * $(512)) + r234_lane[None, :]) / $(2048)) % $(8)) * $(2048)) + (((((r234_row[:, None] * $(512)) + r234_lane[None, :]) / $(512)) % $(4)) * $(512)) + (((r234_row[:, None] * $(512)) + r234_lane[None, :]) % $(512))), dtype=tl.float32)
    r234_right = tl.load($(port_candidate_vto_copy_82) + (((((r234_lane[:, None] * $(12)) + r234_col[None, :]) % $(12)) * $(512)) + ((((r234_lane[:, None] * $(12)) + r234_col[None, :]) / $(12)) % $(512))), dtype=tl.float32)
    r234_value = tl.dot(r234_left, r234_right)
    r234_value = r234_value.to(tl.float32)
    tl.store($(port_candidate_vmm_23) + ((r234_row[:, None] * $(12)) + r234_col[None, :]), r234_value)
  }

private theorem exact_source (reuse : Bool) : (code 32 12 reuse).surfaceBody = slice (body reuse) 1260 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r234_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r234_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r234_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 12) 
    (in0 : 16384 ≤ limits reuse (port_candidate_vto_copy_81 reuse)) (in1 : 6144 ≤ limits reuse (port_candidate_vto_copy_82 reuse)) (out : 384 ≤ limits reuse (port_candidate_vmm_23 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1260 8) s t := by
  let p := prepare M 32 12 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 12 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 12 reuse s⟩
  have ready := prepared M 32 12 reuse s
  let t := work M 32 12 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 32 12 reuse) p.val t.val :=
    ⟨t.property, work_safe M 32 12 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 32 12 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At1260

namespace At1311

private def port_candidate_vto_copy_83 (reuse : Bool) : RegionName := "candidate_vto_copy_83"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_24 (reuse : Bool) : RegionName := "candidate_vmm_24"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_83 := port_candidate_vto_copy_83 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_24 := port_candidate_vmm_24 reuse
  triton {
    r243_row = tl.arange($(rows))
    r243_col = tl.arange($(cols))
    r243_lane = tl.arange($(12))
    r243_left = tl.load($(port_candidate_vto_copy_83) + ((((((r243_row[:, None] * $(12)) + r243_lane[None, :]) / $(48)) % $(8)) * $(48)) + (((((r243_row[:, None] * $(12)) + r243_lane[None, :]) / $(12)) % $(4)) * $(12)) + (((r243_row[:, None] * $(12)) + r243_lane[None, :]) % $(12))), dtype=tl.bfloat16)
    r243_right = tl.load($(port_candidate_vindex_2) + ((((((r243_lane[:, None] * $(512)) + r243_col[None, :]) / $(512)) % $(12)) * $(576)) + (((r243_lane[:, None] * $(512)) + r243_col[None, :]) % $(512)) + $(27648)), dtype=tl.bfloat16)
    r243_value = tl.dot(r243_left, r243_right)
    r243_value = r243_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_24) + ((r243_row[:, None] * $(512)) + r243_col[None, :]), r243_value)
  }

private theorem exact_source (reuse : Bool) : (code 32 512 reuse).surfaceBody = slice (body reuse) 1311 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r243_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r243_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [12] "r243_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 512) 
    (in0 : 384 ≤ limits reuse (port_candidate_vto_copy_83 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 16384 ≤ limits reuse (port_candidate_vmm_24 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1311 8) s t := by
  let p := prepare M 32 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 512 reuse s⟩
  have ready := prepared M 32 512 reuse s
  let t := work M 32 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 32 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 32 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 32 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At1311

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1228

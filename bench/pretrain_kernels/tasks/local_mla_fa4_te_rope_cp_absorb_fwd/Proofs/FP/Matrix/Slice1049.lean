import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1049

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


namespace At1049

private def port_candidate_vto_copy_68 (reuse : Bool) : RegionName := "candidate_vto_copy_68"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_18 (reuse : Bool) : RegionName := "candidate_vmm_18"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_68 := port_candidate_vto_copy_68 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_18 := port_candidate_vmm_18 reuse
  triton {
    r195_row = tl.arange($(rows))
    r195_col = tl.arange($(cols))
    r195_lane = tl.arange($(8))
    r195_left = tl.load($(port_candidate_vto_copy_68) + ((((((r195_row[:, None] * $(8)) + r195_lane[None, :]) / $(32)) % $(8)) * $(32)) + (((((r195_row[:, None] * $(8)) + r195_lane[None, :]) / $(8)) % $(4)) * $(8)) + (((r195_row[:, None] * $(8)) + r195_lane[None, :]) % $(8))), dtype=tl.bfloat16)
    r195_right = tl.load($(port_candidate_vindex_2) + ((((((r195_lane[:, None] * $(512)) + r195_col[None, :]) / $(512)) % $(8)) * $(576)) + (((r195_lane[:, None] * $(512)) + r195_col[None, :]) % $(512)) + $(27648)), dtype=tl.bfloat16)
    r195_value = tl.dot(r195_left, r195_right)
    r195_value = r195_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_18) + ((r195_row[:, None] * $(512)) + r195_col[None, :]), r195_value)
  }

private theorem exact_source (reuse : Bool) : (code 32 512 reuse).surfaceBody = slice (body reuse) 1049 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r195_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r195_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [8] "r195_lane" = some (fun i => i.1.val)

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
    (in0 : 256 ≤ limits reuse (port_candidate_vto_copy_68 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 16384 ≤ limits reuse (port_candidate_vmm_18 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1049 8) s t := by
  let p := prepare M 32 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 512 reuse s⟩
  have ready := prepared M 32 512 reuse s
  let t := work M 32 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 32 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 32 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 32 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At1049

namespace At1067

private def port_candidate_vto_copy_69 (reuse : Bool) : RegionName := "candidate_vto_copy_69"
private def port_candidate_vto_copy_70 (reuse : Bool) : RegionName := "candidate_vto_copy_70"
private def port_candidate_vbmm_15 (reuse : Bool) : RegionName := "candidate_vbmm_15"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_69 := port_candidate_vto_copy_69 reuse
  let port_candidate_vto_copy_70 := port_candidate_vto_copy_70 reuse
  let port_candidate_vbmm_15 := port_candidate_vbmm_15 reuse
  triton {
    r198_row = tl.arange($(rows))
    r198_col = tl.arange($(cols))
    r198_lane = tl.arange($(64))
    for r198_group in range($(8)) {
      r198_left = tl.load($(port_candidate_vto_copy_69) + (((((((r198_group % $(8)) * $(1024)) + (r198_row[:, None] * $(64)) + r198_lane[None, :]) / $(1024)) % $(8)) * $(1024)) + ((((((r198_group % $(8)) * $(1024)) + (r198_row[:, None] * $(64)) + r198_lane[None, :]) / $(64)) % $(16)) * $(64)) + ((((r198_group % $(8)) * $(1024)) + (r198_row[:, None] * $(64)) + r198_lane[None, :]) % $(64))), dtype=tl.float32)
      r198_right = tl.load($(port_candidate_vto_copy_70) + ((((((r198_group % $(8)) * $(2048)) + (r198_lane[:, None] * $(32)) + r198_col[None, :]) % $(32)) * $(64)) + (((((r198_group % $(8)) * $(2048)) + (r198_lane[:, None] * $(32)) + r198_col[None, :]) / $(32)) % $(64))), dtype=tl.float32)
      r198_value = tl.dot(r198_left, r198_right)
      r198_value = r198_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_15) + ((r198_group * $(512)) + (r198_row[:, None] * $(32)) + r198_col[None, :]), r198_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 16 32 reuse).surfaceBody = slice (body reuse) 1067 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r198_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r198_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r198_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r198_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r198_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 16) (colsFit : cols ≤ 32) (groupFits : group < 8)
    (in0 : 8192 ≤ limits reuse (port_candidate_vto_copy_69 reuse)) (in1 : 2048 ≤ limits reuse (port_candidate_vto_copy_70 reuse)) (out : 4096 ≤ limits reuse (port_candidate_vbmm_15 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1067 4) s t := by
  let p := prepare M 16 32 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 16 32 reuse) s p.val :=
    ⟨p.property, prepare_safe M 16 32 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 32 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 16 32 reuse) (seed g u) t ∧ Axes 16 32 t := by
    let t := work M 16 32 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 32 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 16 32 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r198_group"
    (workCode 16 32 reuse) 8 (fun _ u => Axes 16 32 u) advance 0 (by decide) p.val
    (prepared M 16 32 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 32 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At1067

namespace At1081

private def port_candidate_vto_copy_71 (reuse : Bool) : RegionName := "candidate_vto_copy_71"
private def port_candidate_vto_copy_72 (reuse : Bool) : RegionName := "candidate_vto_copy_72"
private def port_candidate_vmm_19 (reuse : Bool) : RegionName := "candidate_vmm_19"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_71 := port_candidate_vto_copy_71 reuse
  let port_candidate_vto_copy_72 := port_candidate_vto_copy_72 reuse
  let port_candidate_vmm_19 := port_candidate_vmm_19 reuse
  triton {
    r201_row = tl.arange($(rows))
    r201_col = tl.arange($(cols))
    r201_lane = tl.arange($(512))
    r201_left = tl.load($(port_candidate_vto_copy_71) + ((((((r201_row[:, None] * $(512)) + r201_lane[None, :]) / $(8192)) % $(8)) * $(8192)) + (((((r201_row[:, None] * $(512)) + r201_lane[None, :]) / $(512)) % $(16)) * $(512)) + (((r201_row[:, None] * $(512)) + r201_lane[None, :]) % $(512))), dtype=tl.float32)
    r201_right = tl.load($(port_candidate_vto_copy_72) + (((((r201_lane[:, None] * $(32)) + r201_col[None, :]) % $(32)) * $(512)) + ((((r201_lane[:, None] * $(32)) + r201_col[None, :]) / $(32)) % $(512))), dtype=tl.float32)
    r201_value = tl.dot(r201_left, r201_right)
    r201_value = r201_value.to(tl.float32)
    tl.store($(port_candidate_vmm_19) + ((r201_row[:, None] * $(32)) + r201_col[None, :]), r201_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 32 reuse).surfaceBody = slice (body reuse) 1081 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r201_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r201_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r201_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 32) 
    (in0 : 65536 ≤ limits reuse (port_candidate_vto_copy_71 reuse)) (in1 : 16384 ≤ limits reuse (port_candidate_vto_copy_72 reuse)) (out : 4096 ≤ limits reuse (port_candidate_vmm_19 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1081 8) s t := by
  let p := prepare M 128 32 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 128 32 reuse) s p.val :=
    ⟨p.property, prepare_safe M 128 32 reuse s⟩
  have ready := prepared M 128 32 reuse s
  let t := work M 128 32 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 128 32 reuse) p.val t.val :=
    ⟨t.property, work_safe M 128 32 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 128 32 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At1081

namespace At1132

private def port_candidate_vto_copy_73 (reuse : Bool) : RegionName := "candidate_vto_copy_73"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_20 (reuse : Bool) : RegionName := "candidate_vmm_20"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_73 := port_candidate_vto_copy_73 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_20 := port_candidate_vmm_20 reuse
  triton {
    r210_row = tl.arange($(rows))
    r210_col = tl.arange($(cols))
    r210_lane = tl.arange($(32))
    r210_left = tl.load($(port_candidate_vto_copy_73) + ((((((r210_row[:, None] * $(32)) + r210_lane[None, :]) / $(512)) % $(8)) * $(512)) + (((((r210_row[:, None] * $(32)) + r210_lane[None, :]) / $(32)) % $(16)) * $(32)) + (((r210_row[:, None] * $(32)) + r210_lane[None, :]) % $(32))), dtype=tl.bfloat16)
    r210_right = tl.load($(port_candidate_vindex_2) + ((((((r210_lane[:, None] * $(512)) + r210_col[None, :]) / $(512)) % $(32)) * $(576)) + (((r210_lane[:, None] * $(512)) + r210_col[None, :]) % $(512)) + $(36864)), dtype=tl.bfloat16)
    r210_value = tl.dot(r210_left, r210_right)
    r210_value = r210_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_20) + ((r210_row[:, None] * $(512)) + r210_col[None, :]), r210_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 512 reuse).surfaceBody = slice (body reuse) 1132 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r210_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r210_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [32] "r210_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 512) 
    (in0 : 4096 ≤ limits reuse (port_candidate_vto_copy_73 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 65536 ≤ limits reuse (port_candidate_vmm_20 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1132 8) s t := by
  let p := prepare M 128 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 128 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 128 512 reuse s⟩
  have ready := prepared M 128 512 reuse s
  let t := work M 128 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 128 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 128 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 128 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At1132

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice1049

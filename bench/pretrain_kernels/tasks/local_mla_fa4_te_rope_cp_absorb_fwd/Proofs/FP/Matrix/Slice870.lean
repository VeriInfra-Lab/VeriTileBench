import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice870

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


namespace At870

private def port_candidate_vto_copy_58 (reuse : Bool) : RegionName := "candidate_vto_copy_58"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_14 (reuse : Bool) : RegionName := "candidate_vmm_14"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_58 := port_candidate_vto_copy_58 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_14 := port_candidate_vmm_14 reuse
  triton {
    r162_row = tl.arange($(rows))
    r162_col = tl.arange($(cols))
    r162_lane = tl.arange($(64))
    r162_left = tl.load($(port_candidate_vto_copy_58) + ((((((r162_row[:, None] * $(64)) + r162_lane[None, :]) / $(1024)) % $(8)) * $(1024)) + (((((r162_row[:, None] * $(64)) + r162_lane[None, :]) / $(64)) % $(16)) * $(64)) + (((r162_row[:, None] * $(64)) + r162_lane[None, :]) % $(64))), dtype=tl.bfloat16)
    r162_right = tl.load($(port_candidate_vindex_2) + ((((((r162_lane[:, None] * $(512)) + r162_col[None, :]) / $(512)) % $(64)) * $(576)) + (((r162_lane[:, None] * $(512)) + r162_col[None, :]) % $(512)) + $(36864)), dtype=tl.bfloat16)
    r162_value = tl.dot(r162_left, r162_right)
    r162_value = r162_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_14) + ((r162_row[:, None] * $(512)) + r162_col[None, :]), r162_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 512 reuse).surfaceBody = slice (body reuse) 870 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r162_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r162_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r162_lane" = some (fun i => i.1.val)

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
    (in0 : 8192 ≤ limits reuse (port_candidate_vto_copy_58 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 65536 ≤ limits reuse (port_candidate_vmm_14 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 870 8) s t := by
  let p := prepare M 128 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 128 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 128 512 reuse s⟩
  have ready := prepared M 128 512 reuse s
  let t := work M 128 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 128 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 128 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 128 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At870

namespace At883

private def port_candidate_vcat_7 (reuse : Bool) : RegionName := if reuse then "candidate_vcat_8" else "candidate_vcat_7"
private def port_candidate_vto_copy_5 (reuse : Bool) : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_11 (reuse : Bool) : RegionName := "candidate_vbmm_11"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vcat_7 := port_candidate_vcat_7 reuse
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5 reuse
  let port_candidate_vbmm_11 := port_candidate_vbmm_11 reuse
  triton {
    r164_row = tl.arange($(rows))
    r164_col = tl.arange($(cols))
    r164_lane = tl.arange($(512))
    for r164_group in range($(8)) {
      r164_left = tl.load($(port_candidate_vcat_7) + (((((((r164_group % $(8)) * $(16384)) + (r164_row[:, None] * $(512)) + r164_lane[None, :]) / $(512)) % $(32)) * $(4096)) + ((((((r164_group % $(8)) * $(16384)) + (r164_row[:, None] * $(512)) + r164_lane[None, :]) / $(16384)) % $(8)) * $(512)) + ((((r164_group % $(8)) * $(16384)) + (r164_row[:, None] * $(512)) + r164_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r164_right = tl.load($(port_candidate_vto_copy_5) + (((((((r164_group % $(8)) * $(65536)) + (r164_lane[:, None] * $(128)) + r164_col[None, :]) / $(65536)) % $(8)) * $(131072)) + (((((r164_group % $(8)) * $(65536)) + (r164_lane[:, None] * $(128)) + r164_col[None, :]) % $(128)) * $(512)) + (((((r164_group % $(8)) * $(65536)) + (r164_lane[:, None] * $(128)) + r164_col[None, :]) / $(128)) % $(512)) + $(65536)), dtype=tl.bfloat16)
      r164_value = tl.dot(r164_left, r164_right)
      r164_value = r164_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_11) + ((r164_group * $(4096)) + (r164_row[:, None] * $(128)) + r164_col[None, :]), r164_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 32 128 reuse).surfaceBody = slice (body reuse) 883 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r164_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r164_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r164_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r164_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r164_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (in0 : 131072 ≤ limits reuse (port_candidate_vcat_7 reuse)) (in1 : 1048576 ≤ limits reuse (port_candidate_vto_copy_5 reuse)) (out : 32768 ≤ limits reuse (port_candidate_vbmm_11 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 883 4) s t := by
  let p := prepare M 32 128 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 128 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 128 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 128 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 32 128 reuse) (seed g u) t ∧ Axes 32 128 t := by
    let t := work M 32 128 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 128 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 32 128 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r164_group"
    (workCode 32 128 reuse) 8 (fun _ u => Axes 32 128 u) advance 0 (by decide) p.val
    (prepared M 32 128 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 128 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At883

namespace At887

private def port_candidate_vmm_1 (reuse : Bool) : RegionName := "candidate_vmm_1"
private def port_candidate_vto_copy_5 (reuse : Bool) : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_12 (reuse : Bool) : RegionName := "candidate_vbmm_12"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1 reuse
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5 reuse
  let port_candidate_vbmm_12 := port_candidate_vbmm_12 reuse
  triton {
    r165_row = tl.arange($(rows))
    r165_col = tl.arange($(cols))
    r165_lane = tl.arange($(128))
    for r165_group in range($(8)) {
      r165_left = tl.load($(port_candidate_vmm_1) + (((((((r165_group % $(8)) * $(4096)) + (r165_row[:, None] * $(128)) + r165_lane[None, :]) / $(128)) % $(32)) * $(1536)) + ((((((r165_group % $(8)) * $(4096)) + (r165_row[:, None] * $(128)) + r165_lane[None, :]) / $(4096)) % $(8)) * $(192)) + ((((r165_group % $(8)) * $(4096)) + (r165_row[:, None] * $(128)) + r165_lane[None, :]) % $(128)) + $(98304)), dtype=tl.bfloat16)
      r165_right = tl.load($(port_candidate_vto_copy_5) + (((((((r165_group % $(8)) * $(65536)) + (r165_lane[:, None] * $(512)) + r165_col[None, :]) / $(65536)) % $(8)) * $(131072)) + ((((((r165_group % $(8)) * $(65536)) + (r165_lane[:, None] * $(512)) + r165_col[None, :]) / $(512)) % $(128)) * $(512)) + ((((r165_group % $(8)) * $(65536)) + (r165_lane[:, None] * $(512)) + r165_col[None, :]) % $(512))), dtype=tl.bfloat16)
      r165_value = tl.dot(r165_left, r165_right)
      r165_value = r165_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_12) + ((r165_group * $(16384)) + (r165_row[:, None] * $(512)) + r165_col[None, :]), r165_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 32 512 reuse).surfaceBody = slice (body reuse) 887 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r165_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r165_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [128] "r165_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r165_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r165_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (in0 : 196608 ≤ limits reuse (port_candidate_vmm_1 reuse)) (in1 : 1048576 ≤ limits reuse (port_candidate_vto_copy_5 reuse)) (out : 131072 ≤ limits reuse (port_candidate_vbmm_12 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 887 4) s t := by
  let p := prepare M 32 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 512 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 512 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 32 512 reuse) (seed g u) t ∧ Axes 32 512 t := by
    let t := work M 32 512 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 512 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 32 512 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r165_group"
    (workCode 32 512 reuse) 8 (fun _ u => Axes 32 512 u) advance 0 (by decide) p.val
    (prepared M 32 512 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 512 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At887

namespace At901

private def port_candidate_vto_copy_59 (reuse : Bool) : RegionName := "candidate_vto_copy_59"
private def port_candidate_vto_copy_60 (reuse : Bool) : RegionName := "candidate_vto_copy_60"
private def port_candidate_vbmm_13 (reuse : Bool) : RegionName := "candidate_vbmm_13"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_59 := port_candidate_vto_copy_59 reuse
  let port_candidate_vto_copy_60 := port_candidate_vto_copy_60 reuse
  let port_candidate_vbmm_13 := port_candidate_vbmm_13 reuse
  triton {
    r168_row = tl.arange($(rows))
    r168_col = tl.arange($(cols))
    r168_lane = tl.arange($(64))
    for r168_group in range($(8)) {
      r168_left = tl.load($(port_candidate_vto_copy_59) + (((((((r168_group % $(8)) * $(768)) + (r168_row[:, None] * $(64)) + r168_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r168_group % $(8)) * $(768)) + (r168_row[:, None] * $(64)) + r168_lane[None, :]) / $(64)) % $(12)) * $(64)) + ((((r168_group % $(8)) * $(768)) + (r168_row[:, None] * $(64)) + r168_lane[None, :]) % $(64))), dtype=tl.float32)
      r168_right = tl.load($(port_candidate_vto_copy_60) + ((((((r168_group % $(8)) * $(1536)) + (r168_lane[:, None] * $(24)) + r168_col[None, :]) % $(24)) * $(64)) + (((((r168_group % $(8)) * $(1536)) + (r168_lane[:, None] * $(24)) + r168_col[None, :]) / $(24)) % $(64))), dtype=tl.float32)
      r168_value = tl.dot(r168_left, r168_right)
      r168_value = r168_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_13) + ((r168_group * $(288)) + (r168_row[:, None] * $(24)) + r168_col[None, :]), r168_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 12 24 reuse).surfaceBody = slice (body reuse) 901 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r168_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r168_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r168_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r168_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r168_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 12) (colsFit : cols ≤ 24) (groupFits : group < 8)
    (in0 : 6144 ≤ limits reuse (port_candidate_vto_copy_59 reuse)) (in1 : 1536 ≤ limits reuse (port_candidate_vto_copy_60 reuse)) (out : 2304 ≤ limits reuse (port_candidate_vbmm_13 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 901 4) s t := by
  let p := prepare M 12 24 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 12 24 reuse) s p.val :=
    ⟨p.property, prepare_safe M 12 24 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 12 24 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 12 24 reuse) (seed g u) t ∧ Axes 12 24 t := by
    let t := work M 12 24 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 12 24 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 12 24 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r168_group"
    (workCode 12 24 reuse) 8 (fun _ u => Axes 12 24 u) advance 0 (by decide) p.val
    (prepared M 12 24 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 12 24 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At901

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice870

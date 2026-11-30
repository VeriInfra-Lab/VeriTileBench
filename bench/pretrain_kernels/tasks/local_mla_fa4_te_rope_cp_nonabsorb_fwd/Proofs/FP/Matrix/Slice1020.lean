import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice1020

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


namespace At1020

private def port_candidate_vto_copy_59  : RegionName := "candidate_vto_copy_59"
private def port_candidate_vto_copy_60  : RegionName := "candidate_vto_copy_60"
private def port_candidate_vbmm_30  : RegionName := "candidate_vbmm_30"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_59 := port_candidate_vto_copy_59
  let port_candidate_vto_copy_60 := port_candidate_vto_copy_60
  let port_candidate_vbmm_30 := port_candidate_vbmm_30
  triton {
    r200_row = tl.arange($(rows))
    r200_col = tl.arange($(cols))
    r200_lane = tl.arange($(192))
    for r200_group in range($(8)) {
      r200_left = tl.load($(port_candidate_vto_copy_59) + (((((((r200_group % $(8)) * $(768)) + (r200_row[:, None] * $(192)) + r200_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r200_group % $(8)) * $(768)) + (r200_row[:, None] * $(192)) + r200_lane[None, :]) / $(192)) % $(4)) * $(192)) + ((((r200_group % $(8)) * $(768)) + (r200_row[:, None] * $(192)) + r200_lane[None, :]) % $(192))), dtype=tl.float32)
      r200_right = tl.load($(port_candidate_vto_copy_60) + (((((((r200_group % $(8)) * $(2304)) + (r200_lane[:, None] * $(12)) + r200_col[None, :]) / $(2304)) % $(8)) * $(2304)) + (((((r200_group % $(8)) * $(2304)) + (r200_lane[:, None] * $(12)) + r200_col[None, :]) % $(12)) * $(192)) + (((((r200_group % $(8)) * $(2304)) + (r200_lane[:, None] * $(12)) + r200_col[None, :]) / $(12)) % $(192))), dtype=tl.float32)
      r200_value = tl.dot(r200_left, r200_right)
      r200_value = r200_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_30) + ((r200_group * $(48)) + (r200_row[:, None] * $(12)) + r200_col[None, :]), r200_value)
    }
  }

private theorem exact_source  : (code 4 12).surfaceBody = slice body 1020 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r200_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r200_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r200_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r200_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r200_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 4) (colsFit : cols ≤ 12) (groupFits : group < 8)
    (in0 : 6144 ≤ limits (port_candidate_vto_copy_59)) (in1 : 18432 ≤ limits (port_candidate_vto_copy_60)) (out : 384 ≤ limits (port_candidate_vbmm_30)) :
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
    ∃ t, Trace (model M) limits (slice body 1020 4) s t := by
  let p := prepare M 4 12 s
  have initial : Trace (model M) limits (axesCode 4 12) s p.val :=
    ⟨p.property, prepare_safe M 4 12 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 12 u) :
      ∃ t, Trace (model M) limits (workCode 4 12) (seed g u) t ∧ Axes 4 12 t := by
    let t := work M 4 12 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 12 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 12 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r200_group"
    (workCode 4 12) 8 (fun _ u => Axes 4 12 u) advance 0 (by decide) p.val
    (prepared M 4 12 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 12).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At1020

namespace At1062

private def port_candidate_vto_copy_61  : RegionName := "candidate_vto_copy_61"
private def port_candidate_vbmm_27  : RegionName := "candidate_vbmm_27"
private def port_candidate_vbmm_31  : RegionName := "candidate_vbmm_31"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_61 := port_candidate_vto_copy_61
  let port_candidate_vbmm_27 := port_candidate_vbmm_27
  let port_candidate_vbmm_31 := port_candidate_vbmm_31
  triton {
    r208_row = tl.arange($(rows))
    r208_col = tl.arange($(cols))
    r208_lane = tl.arange($(12))
    for r208_group in range($(8)) {
      r208_left = tl.load($(port_candidate_vto_copy_61) + (((((((r208_group % $(8)) * $(48)) + (r208_row[:, None] * $(12)) + r208_lane[None, :]) / $(48)) % $(8)) * $(48)) + ((((((r208_group % $(8)) * $(48)) + (r208_row[:, None] * $(12)) + r208_lane[None, :]) / $(12)) % $(4)) * $(12)) + ((((r208_group % $(8)) * $(48)) + (r208_row[:, None] * $(12)) + r208_lane[None, :]) % $(12))), dtype=tl.bfloat16)
      r208_right = tl.load($(port_candidate_vbmm_27) + (((((((r208_group % $(8)) * $(1536)) + (r208_lane[:, None] * $(128)) + r208_col[None, :]) / $(128)) % $(12)) * $(1024)) + ((((((r208_group % $(8)) * $(1536)) + (r208_lane[:, None] * $(128)) + r208_col[None, :]) / $(1536)) % $(8)) * $(128)) + ((((r208_group % $(8)) * $(1536)) + (r208_lane[:, None] * $(128)) + r208_col[None, :]) % $(128)) + $(49152)), dtype=tl.bfloat16)
      r208_value = tl.dot(r208_left, r208_right)
      r208_value = r208_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_31) + ((r208_group * $(512)) + (r208_row[:, None] * $(128)) + r208_col[None, :]), r208_value)
    }
  }

private theorem exact_source  : (code 4 128).surfaceBody = slice body 1062 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r208_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r208_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [12] "r208_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r208_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r208_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 384 ≤ limits (port_candidate_vto_copy_61)) (in1 : 131072 ≤ limits (port_candidate_vbmm_27)) (out : 4096 ≤ limits (port_candidate_vbmm_31)) :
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
    ∃ t, Trace (model M) limits (slice body 1062 4) s t := by
  let p := prepare M 4 128 s
  have initial : Trace (model M) limits (axesCode 4 128) s p.val :=
    ⟨p.property, prepare_safe M 4 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 128 u) :
      ∃ t, Trace (model M) limits (workCode 4 128) (seed g u) t ∧ Axes 4 128 t := by
    let t := work M 4 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 4 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r208_group"
    (workCode 4 128) 8 (fun _ u => Axes 4 128 u) advance 0 (by decide) p.val
    (prepared M 4 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At1062

namespace At1076

private def port_candidate_vto_copy_62  : RegionName := "candidate_vto_copy_62"
private def port_candidate_vto_copy_63  : RegionName := "candidate_vto_copy_63"
private def port_candidate_vbmm_32  : RegionName := "candidate_vbmm_32"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_62 := port_candidate_vto_copy_62
  let port_candidate_vto_copy_63 := port_candidate_vto_copy_63
  let port_candidate_vbmm_32 := port_candidate_vbmm_32
  triton {
    r211_row = tl.arange($(rows))
    r211_col = tl.arange($(cols))
    r211_lane = tl.arange($(192))
    for r211_group in range($(8)) {
      r211_left = tl.load($(port_candidate_vto_copy_62) + (((((((r211_group % $(8)) * $(3072)) + (r211_row[:, None] * $(192)) + r211_lane[None, :]) / $(3072)) % $(8)) * $(3072)) + ((((((r211_group % $(8)) * $(3072)) + (r211_row[:, None] * $(192)) + r211_lane[None, :]) / $(192)) % $(16)) * $(192)) + ((((r211_group % $(8)) * $(3072)) + (r211_row[:, None] * $(192)) + r211_lane[None, :]) % $(192))), dtype=tl.float32)
      r211_right = tl.load($(port_candidate_vto_copy_63) + (((((((r211_group % $(8)) * $(9216)) + (r211_lane[:, None] * $(48)) + r211_col[None, :]) / $(9216)) % $(8)) * $(9216)) + (((((r211_group % $(8)) * $(9216)) + (r211_lane[:, None] * $(48)) + r211_col[None, :]) % $(48)) * $(192)) + (((((r211_group % $(8)) * $(9216)) + (r211_lane[:, None] * $(48)) + r211_col[None, :]) / $(48)) % $(192))), dtype=tl.float32)
      r211_value = tl.dot(r211_left, r211_right)
      r211_value = r211_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_32) + ((r211_group * $(768)) + (r211_row[:, None] * $(48)) + r211_col[None, :]), r211_value)
    }
  }

private theorem exact_source  : (code 16 48).surfaceBody = slice body 1076 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r211_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r211_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r211_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r211_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r211_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 16) (colsFit : cols ≤ 48) (groupFits : group < 8)
    (in0 : 24576 ≤ limits (port_candidate_vto_copy_62)) (in1 : 73728 ≤ limits (port_candidate_vto_copy_63)) (out : 6144 ≤ limits (port_candidate_vbmm_32)) :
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
    ∃ t, Trace (model M) limits (slice body 1076 4) s t := by
  let p := prepare M 16 48 s
  have initial : Trace (model M) limits (axesCode 16 48) s p.val :=
    ⟨p.property, prepare_safe M 16 48 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 48 u) :
      ∃ t, Trace (model M) limits (workCode 16 48) (seed g u) t ∧ Axes 16 48 t := by
    let t := work M 16 48 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 48 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 48 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r211_group"
    (workCode 16 48) 8 (fun _ u => Axes 16 48 u) advance 0 (by decide) p.val
    (prepared M 16 48 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 48).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At1076

namespace At1118

private def port_candidate_vto_copy_64  : RegionName := "candidate_vto_copy_64"
private def port_candidate_vbmm_27  : RegionName := "candidate_vbmm_27"
private def port_candidate_vbmm_33  : RegionName := "candidate_vbmm_33"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_64 := port_candidate_vto_copy_64
  let port_candidate_vbmm_27 := port_candidate_vbmm_27
  let port_candidate_vbmm_33 := port_candidate_vbmm_33
  triton {
    r219_row = tl.arange($(rows))
    r219_col = tl.arange($(cols))
    r219_lane = tl.arange($(48))
    for r219_group in range($(8)) {
      r219_left = tl.load($(port_candidate_vto_copy_64) + (((((((r219_group % $(8)) * $(768)) + (r219_row[:, None] * $(48)) + r219_lane[None, :]) / $(768)) % $(8)) * $(768)) + ((((((r219_group % $(8)) * $(768)) + (r219_row[:, None] * $(48)) + r219_lane[None, :]) / $(48)) % $(16)) * $(48)) + ((((r219_group % $(8)) * $(768)) + (r219_row[:, None] * $(48)) + r219_lane[None, :]) % $(48))), dtype=tl.bfloat16)
      r219_right = tl.load($(port_candidate_vbmm_27) + (((((((r219_group % $(8)) * $(6144)) + (r219_lane[:, None] * $(128)) + r219_col[None, :]) / $(128)) % $(48)) * $(1024)) + ((((((r219_group % $(8)) * $(6144)) + (r219_lane[:, None] * $(128)) + r219_col[None, :]) / $(6144)) % $(8)) * $(128)) + ((((r219_group % $(8)) * $(6144)) + (r219_lane[:, None] * $(128)) + r219_col[None, :]) % $(128)) + $(65536)), dtype=tl.bfloat16)
      r219_value = tl.dot(r219_left, r219_right)
      r219_value = r219_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_33) + ((r219_group * $(2048)) + (r219_row[:, None] * $(128)) + r219_col[None, :]), r219_value)
    }
  }

private theorem exact_source  : (code 16 128).surfaceBody = slice body 1118 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r219_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r219_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [48] "r219_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r219_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r219_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 6144 ≤ limits (port_candidate_vto_copy_64)) (in1 : 131072 ≤ limits (port_candidate_vbmm_27)) (out : 16384 ≤ limits (port_candidate_vbmm_33)) :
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
    ∃ t, Trace (model M) limits (slice body 1118 4) s t := by
  let p := prepare M 16 128 s
  have initial : Trace (model M) limits (axesCode 16 128) s p.val :=
    ⟨p.property, prepare_safe M 16 128 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 16 128 u) :
      ∃ t, Trace (model M) limits (workCode 16 128) (seed g u) t ∧ Axes 16 128 t := by
    let t := work M 16 128 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 16 128 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 16 128 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r219_group"
    (workCode 16 128) 8 (fun _ u => Axes 16 128 u) advance 0 (by decide) p.val
    (prepared M 16 128 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 16 128).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At1118

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Matrix.Slice1020

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateHeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice557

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


namespace At557

private def port_candidate_vto_copy_41 (reuse : Bool) : RegionName := "candidate_vto_copy_41"
private def port_candidate_vto_copy_42 (reuse : Bool) : RegionName := "candidate_vto_copy_42"
private def port_candidate_vmm_7 (reuse : Bool) : RegionName := "candidate_vmm_7"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_41 := port_candidate_vto_copy_41 reuse
  let port_candidate_vto_copy_42 := port_candidate_vto_copy_42 reuse
  let port_candidate_vmm_7 := port_candidate_vmm_7 reuse
  triton {
    r105_row = tl.arange($(rows))
    r105_col = tl.arange($(cols))
    r105_lane = tl.arange($(512))
    r105_left = tl.load($(port_candidate_vto_copy_41) + ((((((r105_row[:, None] * $(512)) + r105_lane[None, :]) / $(8192)) % $(8)) * $(8192)) + (((((r105_row[:, None] * $(512)) + r105_lane[None, :]) / $(512)) % $(16)) * $(512)) + (((r105_row[:, None] * $(512)) + r105_lane[None, :]) % $(512))), dtype=tl.float32)
    r105_right = tl.load($(port_candidate_vto_copy_42) + (((((r105_lane[:, None] * $(16)) + r105_col[None, :]) % $(16)) * $(512)) + ((((r105_lane[:, None] * $(16)) + r105_col[None, :]) / $(16)) % $(512))), dtype=tl.float32)
    r105_value = tl.dot(r105_left, r105_right)
    r105_value = r105_value.to(tl.float32)
    tl.store($(port_candidate_vmm_7) + ((r105_row[:, None] * $(16)) + r105_col[None, :]), r105_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 16 reuse).surfaceBody = slice (body reuse) 557 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r105_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r105_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r105_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 16) 
    (in0 : 65536 ≤ limits reuse (port_candidate_vto_copy_41 reuse)) (in1 : 8192 ≤ limits reuse (port_candidate_vto_copy_42 reuse)) (out : 2048 ≤ limits reuse (port_candidate_vmm_7 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 557 8) s t := by
  let p := prepare M 128 16 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 128 16 reuse) s p.val :=
    ⟨p.property, prepare_safe M 128 16 reuse s⟩
  have ready := prepared M 128 16 reuse s
  let t := work M 128 16 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 128 16 reuse) p.val t.val :=
    ⟨t.property, work_safe M 128 16 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 128 16 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At557

namespace At608

private def port_candidate_vto_copy_43 (reuse : Bool) : RegionName := "candidate_vto_copy_43"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_8 (reuse : Bool) : RegionName := "candidate_vmm_8"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_43 := port_candidate_vto_copy_43 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_8 := port_candidate_vmm_8 reuse
  triton {
    r114_row = tl.arange($(rows))
    r114_col = tl.arange($(cols))
    r114_lane = tl.arange($(16))
    r114_left = tl.load($(port_candidate_vto_copy_43) + ((((((r114_row[:, None] * $(16)) + r114_lane[None, :]) / $(256)) % $(8)) * $(256)) + (((((r114_row[:, None] * $(16)) + r114_lane[None, :]) / $(16)) % $(16)) * $(16)) + (((r114_row[:, None] * $(16)) + r114_lane[None, :]) % $(16))), dtype=tl.bfloat16)
    r114_right = tl.load($(port_candidate_vindex_2) + ((((((r114_lane[:, None] * $(512)) + r114_col[None, :]) / $(512)) % $(16)) * $(576)) + (((r114_lane[:, None] * $(512)) + r114_col[None, :]) % $(512)) + $(36864)), dtype=tl.bfloat16)
    r114_value = tl.dot(r114_left, r114_right)
    r114_value = r114_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_8) + ((r114_row[:, None] * $(512)) + r114_col[None, :]), r114_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 512 reuse).surfaceBody = slice (body reuse) 608 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r114_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r114_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [16] "r114_lane" = some (fun i => i.1.val)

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
    (in0 : 2048 ≤ limits reuse (port_candidate_vto_copy_43 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 65536 ≤ limits reuse (port_candidate_vmm_8 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 608 8) s t := by
  let p := prepare M 128 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 128 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 128 512 reuse s⟩
  have ready := prepared M 128 512 reuse s
  let t := work M 128 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 128 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 128 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 128 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At608

namespace At621

private def port_candidate_vcat_6 (reuse : Bool) : RegionName := "candidate_vcat_6"
private def port_candidate_vto_copy_5 (reuse : Bool) : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_6 (reuse : Bool) : RegionName := "candidate_vbmm_6"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vcat_6 := port_candidate_vcat_6 reuse
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5 reuse
  let port_candidate_vbmm_6 := port_candidate_vbmm_6 reuse
  triton {
    r116_row = tl.arange($(rows))
    r116_col = tl.arange($(cols))
    r116_lane = tl.arange($(512))
    for r116_group in range($(8)) {
      r116_left = tl.load($(port_candidate_vcat_6) + (((((((r116_group % $(8)) * $(16384)) + (r116_row[:, None] * $(512)) + r116_lane[None, :]) / $(512)) % $(32)) * $(4096)) + ((((((r116_group % $(8)) * $(16384)) + (r116_row[:, None] * $(512)) + r116_lane[None, :]) / $(16384)) % $(8)) * $(512)) + ((((r116_group % $(8)) * $(16384)) + (r116_row[:, None] * $(512)) + r116_lane[None, :]) % $(512))), dtype=tl.bfloat16)
      r116_right = tl.load($(port_candidate_vto_copy_5) + (((((((r116_group % $(8)) * $(65536)) + (r116_lane[:, None] * $(128)) + r116_col[None, :]) / $(65536)) % $(8)) * $(131072)) + (((((r116_group % $(8)) * $(65536)) + (r116_lane[:, None] * $(128)) + r116_col[None, :]) % $(128)) * $(512)) + (((((r116_group % $(8)) * $(65536)) + (r116_lane[:, None] * $(128)) + r116_col[None, :]) / $(128)) % $(512)) + $(65536)), dtype=tl.bfloat16)
      r116_value = tl.dot(r116_left, r116_right)
      r116_value = r116_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_6) + ((r116_group * $(4096)) + (r116_row[:, None] * $(128)) + r116_col[None, :]), r116_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 32 128 reuse).surfaceBody = slice (body reuse) 621 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r116_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r116_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r116_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r116_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r116_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (in0 : 131072 ≤ limits reuse (port_candidate_vcat_6 reuse)) (in1 : 1048576 ≤ limits reuse (port_candidate_vto_copy_5 reuse)) (out : 32768 ≤ limits reuse (port_candidate_vbmm_6 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 621 4) s t := by
  let p := prepare M 32 128 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 128 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 128 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 128 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 32 128 reuse) (seed g u) t ∧ Axes 32 128 t := by
    let t := work M 32 128 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 128 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 32 128 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r116_group"
    (workCode 32 128 reuse) 8 (fun _ u => Axes 32 128 u) advance 0 (by decide) p.val
    (prepared M 32 128 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 128 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.PermutePair (store16 plus16)

def FirstValues (s : State Word) : Prop :=
  ∀ (g : Fin 8) (i : Fin 512),
    s.mem "candidate_vcat_6" (g.val * 512 + i.val) = bf ScoreWitness.keyLatent

private theorem value_head_off_first_lane (group column lane : Nat) (fitsColumn : column < 128)
    (fitsLane : lane < 512) :
    (group * 131072 + column * 512 + lane + 65536) / 512 % 256 ≠ 0 := by
  have divide : (group * 131072 + column * 512 + lane + 65536) / 512 =
      group * 256 + column + 128 := by omega
  rw [divide]
  omega

private def address {m n : Nat} (g : Nat) (i : TileIndex [m,n]) :=
  g * 4096 + i.1.val * 128 + i.2.1.val

private theorem injective_address (m n g : Nat) (columns : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem words (rest : Algebra Word) (m n : Nat) (reuse : Bool) (s : State Word)
    (g : Fin 8) (axes : Axes m n s) (colsFit : n ≤ 128)
    (left : FirstValues s)
    (right : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun j => bf (if j / 512 % 256 = 0 ∧ j % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (i : TileIndex [m,n]) (first : i.1.val = 0) :
    (work rest m n reuse s g.val axes).val.mem "candidate_vbmm_6" (address g.val i) = bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_6" (address g.val) _ _ i (injective_address m n g.val colsFit)]
  try dsimp only
  have gh := g.isLt
  have ch : i.2.1.val < 128 := i.2.1.isLt.trans_le colsFit
  have lhs (l : Fin 512) :
      (let x := g.val%8*16384+i.1.val*512+l.val
       (s.mem "candidate_vcat_6" (x/512%32*4096+x/16384%8*512+x%512)).read .bf16) =
        store16 ScoreWitness.keyLatent := by
    let x := g.val%8*16384+i.1.val*512+l.val
    have lh := l.isLt
    change (s.mem "candidate_vcat_6" (x/512%32*4096+x/16384%8*512+x%512)).read .bf16 = _
    have same : x/512%32*4096+x/16384%8*512+x%512 = g.val * 512 + l.val := by
      dsimp only [x]
      rw [first]
      omega
    rw [same,left g l,read_bf]
  have rhs (l : Fin 512) :
      (let x := g.val%8*65536+l.val*128+i.2.1.val
       (s.mem "candidate_vto_copy_5" (x/65536%8*131072+x%128*512+x/128%512+65536)).read .bf16) =
        store16 plus16 := by
    let x := g.val%8*65536+l.val*128+i.2.1.val
    have lh := l.isLt
    change (s.mem "candidate_vto_copy_5" (x/65536%8*131072+x%128*512+x/128%512+65536)).read .bf16 = _
    have same : x/65536%8*131072+x%128*512+x/128%512+65536 =
        g.val * 131072 + i.2.1.val * 512 + l.val + 65536 := by dsimp only [x]; omega
    rw [same,right _ (by omega),read_bf]
    have off := value_head_off_first_lane g.val i.2.1.val l.val ch lh
    simp [off]
  apply zero_result rest
  intro l
  erw [lhs l,rhs l]
  exact ValueWords.latent_times_zero

private theorem frame (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (g : Nat) (axes : Axes 32 128 s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_6" ∨ ∀ i : TileIndex [32,128], off ≠ address g i) :
    (work rest 32 128 reuse s g axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_6" (address g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

def FirstRows (s : State Word) : Prop :=
  ∀ (g : Fin 8) (lane : Fin 128),
    s.mem "candidate_vbmm_6" (g.val * 4096 + lane.val) = bf plus16

private structure Progress (s : State Word) (g : Nat) (a : State Word) : Prop where
  axes : Axes 32 128 a
  data : ∀ (head : Fin 8) (lane : Fin 128), head.val < g →
    a.mem "candidate_vbmm_6" (head.val * 4096 + lane.val) = bf plus16
  frame : ∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_6" ∨ 131072 ≤ off → a.mem r off = s.mem r off

attribute [local irreducible] prepare work in
theorem execute_formed (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (value : FirstValues s)
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576 (fun j =>
      bf (if j / 512 % 256 = 0 ∧ j % 512 = 0 then ScoreWitness.keyWeight else plus16)))
 :
    ∃ t, Trace (model rest) (limits reuse) (slice (body reuse) 621 4) s t ∧ FirstRows t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_6" ∨ 131072 ≤ off → t.mem r off = s.mem r off) := by
  let a := prepare rest 32 128 reuse s
  have first : Trace (model rest) (limits reuse) (axesCode 32 128 reuse) s a.val :=
    ⟨a.property,prepare_safe rest 32 128 reuse s⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have init : Progress s 0 a.val :=
    ⟨prepared rest 32 128 reuse s,fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun r off _ => congrFun (congrFun same r) off⟩
  have advance (g : Nat) (z : State Word) (live : g < 8) (valid : Progress s g z) :
      ∃ t, Trace (model rest) (limits reuse) (workCode 32 128 reuse) (z.setReg "r116_group" .nat [] (fun _ => g)) t ∧
        Progress s (g + 1) t := by
    let t := work rest 32 128 reuse z g valid.axes
    have traced : Trace (model rest) (limits reuse) (workCode 32 128 reuse) (z.setReg "r116_group" .nat [] (fun _ => g)) t.val :=
      ⟨t.property,work_safe rest 32 128 reuse z g valid.axes (Nat.le_refl _) (Nat.le_refl _) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
    have v : FirstValues z := fun h i =>
      (valid.frame "candidate_vcat_6" _ (Or.inl (by decide))).trans (value h i)
    have w := memory_preserve valid.frame (by decide : ("candidate_vto_copy_5" : RegionName) ≠ "candidate_vbmm_6") weights
    refine ⟨t.val,traced,keep_axes rest 32 128 reuse z g valid.axes,?_,?_⟩
    · intro head lane done
      by_cases before : head.val < g
      · have lh := lane.isLt
        have outside (i : TileIndex [32,128]) : head.val * 4096 + lane.val ≠ address g i := by
          unfold address
          omega
        exact (frame rest reuse z g valid.axes "candidate_vbmm_6" _ (Or.inr outside)).trans (valid.data head lane before)
      · have current : head.val = g := by omega
        let i : TileIndex [32,128] := (0,lane,PUnit.unit)
        have matched : address g i = head.val * 4096 + lane.val := by simp [address,i,current]
        rw [← matched]
        exact words rest 32 128 reuse z ⟨g,live⟩ valid.axes (Nat.le_refl _) v w i rfl
    · intro r off safe
      have away : r ≠ "candidate_vbmm_6" ∨ ∀ i : TileIndex [32,128], off ≠ address g i := by
        refine safe.imp_right (fun far i => ?_)
        have hr := i.1.isLt
        have hc := i.2.1.isLt
        unfold address
        omega
      exact (frame rest reuse z g valid.axes r off away).trans (valid.frame r off safe)
  obtain ⟨t, ran, safe, found⟩ := RankLoop.range_checked (model rest) (limits reuse)
    "r116_group" (workCode 32 128 reuse) 8 (Progress s) advance 0 (by decide) a.val init
  have combinedTrace := pin (first.concat (Trace.rangeStmt ran safe)) (partition 32 128 reuse).symm
  exact ⟨t, pin combinedTrace (exact_source reuse), fun g i => found.data g i g.isLt, found.frame⟩

#axiomsClean execute_formed

end At621

namespace At625

private def port_candidate_vmm_1 (reuse : Bool) : RegionName := "candidate_vmm_1"
private def port_candidate_vto_copy_5 (reuse : Bool) : RegionName := "candidate_vto_copy_5"
private def port_candidate_vbmm_7 (reuse : Bool) : RegionName := "candidate_vbmm_7"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1 reuse
  let port_candidate_vto_copy_5 := port_candidate_vto_copy_5 reuse
  let port_candidate_vbmm_7 := port_candidate_vbmm_7 reuse
  triton {
    r117_row = tl.arange($(rows))
    r117_col = tl.arange($(cols))
    r117_lane = tl.arange($(128))
    for r117_group in range($(8)) {
      r117_left = tl.load($(port_candidate_vmm_1) + (((((((r117_group % $(8)) * $(4096)) + (r117_row[:, None] * $(128)) + r117_lane[None, :]) / $(128)) % $(32)) * $(1536)) + ((((((r117_group % $(8)) * $(4096)) + (r117_row[:, None] * $(128)) + r117_lane[None, :]) / $(4096)) % $(8)) * $(192)) + ((((r117_group % $(8)) * $(4096)) + (r117_row[:, None] * $(128)) + r117_lane[None, :]) % $(128)) + $(49152)), dtype=tl.bfloat16)
      r117_right = tl.load($(port_candidate_vto_copy_5) + (((((((r117_group % $(8)) * $(65536)) + (r117_lane[:, None] * $(512)) + r117_col[None, :]) / $(65536)) % $(8)) * $(131072)) + ((((((r117_group % $(8)) * $(65536)) + (r117_lane[:, None] * $(512)) + r117_col[None, :]) / $(512)) % $(128)) * $(512)) + ((((r117_group % $(8)) * $(65536)) + (r117_lane[:, None] * $(512)) + r117_col[None, :]) % $(512))), dtype=tl.bfloat16)
      r117_value = tl.dot(r117_left, r117_right)
      r117_value = r117_value.to(tl.bfloat16)
      tl.store($(port_candidate_vbmm_7) + ((r117_group * $(16384)) + (r117_row[:, None] * $(512)) + r117_col[None, :]), r117_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 32 512 reuse).surfaceBody = slice (body reuse) 625 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r117_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r117_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [128] "r117_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r117_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r117_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (in0 : 196608 ≤ limits reuse (port_candidate_vmm_1 reuse)) (in1 : 1048576 ≤ limits reuse (port_candidate_vto_copy_5 reuse)) (out : 131072 ≤ limits reuse (port_candidate_vbmm_7 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 625 4) s t := by
  let p := prepare M 32 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 512 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 512 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 32 512 reuse) (seed g u) t ∧ Axes 32 512 t := by
    let t := work M 32 512 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 512 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 32 512 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r117_group"
    (workCode 32 512 reuse) 8 (fun _ u => Axes 32 512 u) advance 0 (by decide) p.val
    (prepared M 32 512 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 512 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At625

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice557

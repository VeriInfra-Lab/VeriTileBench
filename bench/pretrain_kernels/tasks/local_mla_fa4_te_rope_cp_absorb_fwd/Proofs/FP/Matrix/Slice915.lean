import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice915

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


namespace At915

private def port_candidate_vto_copy_61 (reuse : Bool) : RegionName := "candidate_vto_copy_61"
private def port_candidate_vto_copy_62 (reuse : Bool) : RegionName := "candidate_vto_copy_62"
private def port_candidate_vmm_15 (reuse : Bool) : RegionName := "candidate_vmm_15"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_61 := port_candidate_vto_copy_61 reuse
  let port_candidate_vto_copy_62 := port_candidate_vto_copy_62 reuse
  let port_candidate_vmm_15 := port_candidate_vmm_15 reuse
  triton {
    r171_row = tl.arange($(rows))
    r171_col = tl.arange($(cols))
    r171_lane = tl.arange($(512))
    r171_left = tl.load($(port_candidate_vto_copy_61) + ((((((r171_row[:, None] * $(512)) + r171_lane[None, :]) / $(6144)) % $(8)) * $(6144)) + (((((r171_row[:, None] * $(512)) + r171_lane[None, :]) / $(512)) % $(12)) * $(512)) + (((r171_row[:, None] * $(512)) + r171_lane[None, :]) % $(512))), dtype=tl.float32)
    r171_right = tl.load($(port_candidate_vto_copy_62) + (((((r171_lane[:, None] * $(24)) + r171_col[None, :]) % $(24)) * $(512)) + ((((r171_lane[:, None] * $(24)) + r171_col[None, :]) / $(24)) % $(512))), dtype=tl.float32)
    r171_value = tl.dot(r171_left, r171_right)
    r171_value = r171_value.to(tl.float32)
    tl.store($(port_candidate_vmm_15) + ((r171_row[:, None] * $(24)) + r171_col[None, :]), r171_value)
  }

private theorem exact_source (reuse : Bool) : (code 96 24 reuse).surfaceBody = slice (body reuse) 915 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r171_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r171_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r171_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 96) (colsFit : cols ≤ 24) 
    (in0 : 49152 ≤ limits reuse (port_candidate_vto_copy_61 reuse)) (in1 : 12288 ≤ limits reuse (port_candidate_vto_copy_62 reuse)) (out : 2304 ≤ limits reuse (port_candidate_vmm_15 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 915 8) s t := by
  let p := prepare M 96 24 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 96 24 reuse) s p.val :=
    ⟨p.property, prepare_safe M 96 24 reuse s⟩
  have ready := prepared M 96 24 reuse s
  let t := work M 96 24 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 96 24 reuse) p.val t.val :=
    ⟨t.property, work_safe M 96 24 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 96 24 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At915

namespace At966

private def port_candidate_vto_copy_63 (reuse : Bool) : RegionName := "candidate_vto_copy_63"
private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vmm_16 (reuse : Bool) : RegionName := "candidate_vmm_16"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_63 := port_candidate_vto_copy_63 reuse
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vmm_16 := port_candidate_vmm_16 reuse
  triton {
    r180_row = tl.arange($(rows))
    r180_col = tl.arange($(cols))
    r180_lane = tl.arange($(24))
    r180_left = tl.load($(port_candidate_vto_copy_63) + ((((((r180_row[:, None] * $(24)) + r180_lane[None, :]) / $(288)) % $(8)) * $(288)) + (((((r180_row[:, None] * $(24)) + r180_lane[None, :]) / $(24)) % $(12)) * $(24)) + (((r180_row[:, None] * $(24)) + r180_lane[None, :]) % $(24))), dtype=tl.bfloat16)
    r180_right = tl.load($(port_candidate_vindex_2) + ((((((r180_lane[:, None] * $(512)) + r180_col[None, :]) / $(512)) % $(24)) * $(576)) + (((r180_lane[:, None] * $(512)) + r180_col[None, :]) % $(512))), dtype=tl.bfloat16)
    r180_value = tl.dot(r180_left, r180_right)
    r180_value = r180_value.to(tl.bfloat16)
    tl.store($(port_candidate_vmm_16) + ((r180_row[:, None] * $(512)) + r180_col[None, :]), r180_value)
  }

private theorem exact_source (reuse : Bool) : (code 96 512 reuse).surfaceBody = slice (body reuse) 966 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r180_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r180_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [24] "r180_lane" = some (fun i => i.1.val)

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
    (in0 : 2304 ≤ limits reuse (port_candidate_vto_copy_63 reuse)) (in1 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : 49152 ≤ limits reuse (port_candidate_vmm_16 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 966 8) s t := by
  let p := prepare M 96 512 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 96 512 reuse) s p.val :=
    ⟨p.property, prepare_safe M 96 512 reuse s⟩
  have ready := prepared M 96 512 reuse s
  let t := work M 96 512 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 96 512 reuse) p.val t.val :=
    ⟨t.property, work_safe M 96 512 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 96 512 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At966

namespace At984

private def port_candidate_vto_copy_64 (reuse : Bool) : RegionName := "candidate_vto_copy_64"
private def port_candidate_vto_copy_65 (reuse : Bool) : RegionName := "candidate_vto_copy_65"
private def port_candidate_vbmm_14 (reuse : Bool) : RegionName := "candidate_vbmm_14"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_64 := port_candidate_vto_copy_64 reuse
  let port_candidate_vto_copy_65 := port_candidate_vto_copy_65 reuse
  let port_candidate_vbmm_14 := port_candidate_vbmm_14 reuse
  triton {
    r183_row = tl.arange($(rows))
    r183_col = tl.arange($(cols))
    r183_lane = tl.arange($(64))
    for r183_group in range($(8)) {
      r183_left = tl.load($(port_candidate_vto_copy_64) + (((((((r183_group % $(8)) * $(256)) + (r183_row[:, None] * $(64)) + r183_lane[None, :]) / $(256)) % $(8)) * $(256)) + ((((((r183_group % $(8)) * $(256)) + (r183_row[:, None] * $(64)) + r183_lane[None, :]) / $(64)) % $(4)) * $(64)) + ((((r183_group % $(8)) * $(256)) + (r183_row[:, None] * $(64)) + r183_lane[None, :]) % $(64))), dtype=tl.float32)
      r183_right = tl.load($(port_candidate_vto_copy_65) + ((((((r183_group % $(8)) * $(512)) + (r183_lane[:, None] * $(8)) + r183_col[None, :]) % $(8)) * $(64)) + (((((r183_group % $(8)) * $(512)) + (r183_lane[:, None] * $(8)) + r183_col[None, :]) / $(8)) % $(64))), dtype=tl.float32)
      r183_value = tl.dot(r183_left, r183_right)
      r183_value = r183_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_14) + ((r183_group * $(32)) + (r183_row[:, None] * $(8)) + r183_col[None, :]), r183_value)
    }
  }

private theorem exact_source (reuse : Bool) : (code 4 8 reuse).surfaceBody = slice (body reuse) 984 4 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  match ((code rows cols reuse).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r183_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r183_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r183_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r183_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat) (reuse : Bool) :
    (code rows cols reuse).surfaceBody = axesCode rows cols reuse ++
      [.forRangeDyn "r183_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols reuse)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 4) (colsFit : cols ≤ 8) (groupFits : group < 8)
    (in0 : 2048 ≤ limits reuse (port_candidate_vto_copy_64 reuse)) (in1 : 512 ≤ limits reuse (port_candidate_vto_copy_65 reuse)) (out : 256 ≤ limits reuse (port_candidate_vbmm_14 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 984 4) s t := by
  let p := prepare M 4 8 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 4 8 reuse) s p.val :=
    ⟨p.property, prepare_safe M 4 8 reuse s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 4 8 u) :
      ∃ t, Trace (model M) (limits reuse) (workCode 4 8 reuse) (seed g u) t ∧ Axes 4 8 t := by
    let t := work M 4 8 reuse u g h
    exact ⟨t.val, ⟨t.property, work_safe M 4 8 reuse u g h (by decide) (by decide) live (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩,
      keep_axes M 4 8 reuse u g h⟩
  obtain ⟨t, ran, safe, _⟩ := RankLoop.range_checked (model M) (limits reuse) "r183_group"
    (workCode 4 8 reuse) 8 (fun _ u => Axes 4 8 u) advance 0 (by decide) p.val
    (prepared M 4 8 reuse s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 4 8 reuse).symm
  exact ⟨t, pin all (exact_source reuse)⟩

#axiomsClean execute

end At984

namespace At998

private def port_candidate_vto_copy_66 (reuse : Bool) : RegionName := "candidate_vto_copy_66"
private def port_candidate_vto_copy_67 (reuse : Bool) : RegionName := "candidate_vto_copy_67"
private def port_candidate_vmm_17 (reuse : Bool) : RegionName := "candidate_vmm_17"

private def code (rows cols : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vto_copy_66 := port_candidate_vto_copy_66 reuse
  let port_candidate_vto_copy_67 := port_candidate_vto_copy_67 reuse
  let port_candidate_vmm_17 := port_candidate_vmm_17 reuse
  triton {
    r186_row = tl.arange($(rows))
    r186_col = tl.arange($(cols))
    r186_lane = tl.arange($(512))
    r186_left = tl.load($(port_candidate_vto_copy_66) + ((((((r186_row[:, None] * $(512)) + r186_lane[None, :]) / $(2048)) % $(8)) * $(2048)) + (((((r186_row[:, None] * $(512)) + r186_lane[None, :]) / $(512)) % $(4)) * $(512)) + (((r186_row[:, None] * $(512)) + r186_lane[None, :]) % $(512))), dtype=tl.float32)
    r186_right = tl.load($(port_candidate_vto_copy_67) + (((((r186_lane[:, None] * $(8)) + r186_col[None, :]) % $(8)) * $(512)) + ((((r186_lane[:, None] * $(8)) + r186_col[None, :]) / $(8)) % $(512))), dtype=tl.float32)
    r186_value = tl.dot(r186_left, r186_right)
    r186_value = r186_value.to(tl.float32)
    tl.store($(port_candidate_vmm_17) + ((r186_row[:, None] * $(8)) + r186_col[None, :]), r186_value)
  }

private theorem exact_source (reuse : Bool) : (code 32 8 reuse).surfaceBody = slice (body reuse) 998 8 := by
  cases reuse <;> rfl

private abbrev axesCode (rows cols : Nat) (reuse : Bool) := (code rows cols reuse).surfaceBody.take 3

private def workCode (rows cols : Nat) (reuse : Bool) : List ComputeStmt :=
  (code rows cols reuse).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r186_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r186_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r186_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 8) 
    (in0 : 16384 ≤ limits reuse (port_candidate_vto_copy_66 reuse)) (in1 : 4096 ≤ limits reuse (port_candidate_vto_copy_67 reuse)) (out : 256 ≤ limits reuse (port_candidate_vmm_17 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 998 8) s t := by
  let p := prepare M 32 8 reuse s
  have initial : Trace (model M) (limits reuse) (axesCode 32 8 reuse) s p.val :=
    ⟨p.property, prepare_safe M 32 8 reuse s⟩
  have ready := prepared M 32 8 reuse s
  let t := work M 32 8 reuse p.val ready
  have traced : Trace (model M) (limits reuse) (workCode 32 8 reuse) p.val t.val :=
    ⟨t.property, work_safe M 32 8 reuse p.val ready (by decide) (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 32 8 reuse).symm) (exact_source reuse)⟩

#axiomsClean execute

end At998

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Matrix.Slice915

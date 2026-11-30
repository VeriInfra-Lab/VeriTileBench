import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At439

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.candidate.surfaceBody
noncomputable abbrev limits := BufferBounds.bounds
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


namespace At439

private def port_candidate_vto_copy_27  : RegionName := "candidate_vto_copy_27"
private def port_candidate_vto_copy_28  : RegionName := "candidate_vto_copy_28"
private def port_candidate_vbmm_4  : RegionName := "candidate_vbmm_4"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_27 := port_candidate_vto_copy_27
  let port_candidate_vto_copy_28 := port_candidate_vto_copy_28
  let port_candidate_vbmm_4 := port_candidate_vbmm_4
  triton {
    r85_row = tl.arange($(rows))
    r85_col = tl.arange($(cols))
    r85_lane = tl.arange($(64))
    for r85_group in range($(8)) {
      r85_left = tl.load($(port_candidate_vto_copy_27) + (((((((r85_group % $(8)) * $(2048)) + (r85_row[:, None] * $(64)) + r85_lane[None, :]) / $(2048)) % $(8)) * $(2048)) + ((((((r85_group % $(8)) * $(2048)) + (r85_row[:, None] * $(64)) + r85_lane[None, :]) / $(64)) % $(32)) * $(64)) + ((((r85_group % $(8)) * $(2048)) + (r85_row[:, None] * $(64)) + r85_lane[None, :]) % $(64))), dtype=tl.float32)
      r85_right = tl.load($(port_candidate_vto_copy_28) + ((((((r85_group % $(8)) * $(4096)) + (r85_lane[:, None] * $(64)) + r85_col[None, :]) % $(64)) * $(64)) + (((((r85_group % $(8)) * $(4096)) + (r85_lane[:, None] * $(64)) + r85_col[None, :]) / $(64)) % $(64))), dtype=tl.float32)
      r85_value = tl.dot(r85_left, r85_right)
      r85_value = r85_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_4) + ((r85_group * $(2048)) + (r85_row[:, None] * $(64)) + r85_col[None, :]), r85_value)
    }
  }

private theorem exact_source  : (code 32 64).surfaceBody = slice body 439 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r85_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r85_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [64] "r85_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r85_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r85_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 32) (colsFit : cols ≤ 64) (groupFits : group < 8)
    (in0 : 16384 ≤ limits (port_candidate_vto_copy_27)) (in1 : 4096 ≤ limits (port_candidate_vto_copy_28)) (out : 16384 ≤ limits (port_candidate_vbmm_4)) :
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
    ∃ t, Trace (model M) limits (slice body 439 4) s t := by
  let p := prepare M 32 64 s
  have initial : Trace (model M) limits (axesCode 32 64) s p.val :=
    ⟨p.property, prepare_safe M 32 64 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 64 u) :
      ∃ t, Trace (model M) limits (workCode 32 64) (seed g u) t ∧ Axes 32 64 t := by
    let t := work M 32 64 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 64 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 32 64 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r85_group"
    (workCode 32 64) 8 (fun _ u => Axes 32 64 u) advance 0 (by decide) p.val
    (prepared M 32 64 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 64).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At439

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At439

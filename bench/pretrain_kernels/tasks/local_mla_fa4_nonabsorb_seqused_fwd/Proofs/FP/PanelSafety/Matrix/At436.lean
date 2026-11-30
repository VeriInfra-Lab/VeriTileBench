import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Matrix.At436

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


namespace At436

private def port_candidate_vto_copy_25  : RegionName := "candidate_vto_copy_25"
private def port_candidate_vto_copy_26  : RegionName := "candidate_vto_copy_26"
private def port_candidate_vbmm_6  : RegionName := "candidate_vbmm_6"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_25 := port_candidate_vto_copy_25
  let port_candidate_vto_copy_26 := port_candidate_vto_copy_26
  let port_candidate_vbmm_6 := port_candidate_vbmm_6
  triton {
    r86_row = tl.arange($(rows))
    r86_col = tl.arange($(cols))
    r86_lane = tl.arange($(192))
    for r86_group in range($(8)) {
      r86_left = tl.load($(port_candidate_vto_copy_25) + (((((((r86_group % $(8)) * $(6144)) + (r86_row[:, None] * $(192)) + r86_lane[None, :]) / $(6144)) % $(8)) * $(6144)) + ((((((r86_group % $(8)) * $(6144)) + (r86_row[:, None] * $(192)) + r86_lane[None, :]) / $(192)) % $(32)) * $(192)) + ((((r86_group % $(8)) * $(6144)) + (r86_row[:, None] * $(192)) + r86_lane[None, :]) % $(192))), dtype=tl.float32)
      r86_right = tl.load($(port_candidate_vto_copy_26) + (((((((r86_group % $(8)) * $(12288)) + (r86_lane[:, None] * $(64)) + r86_col[None, :]) / $(12288)) % $(8)) * $(12288)) + (((((r86_group % $(8)) * $(12288)) + (r86_lane[:, None] * $(64)) + r86_col[None, :]) % $(64)) * $(192)) + (((((r86_group % $(8)) * $(12288)) + (r86_lane[:, None] * $(64)) + r86_col[None, :]) / $(64)) % $(192))), dtype=tl.float32)
      r86_value = tl.dot(r86_left, r86_right)
      r86_value = r86_value.to(tl.float32)
      tl.store($(port_candidate_vbmm_6) + ((r86_group * $(2048)) + (r86_row[:, None] * $(64)) + r86_col[None, :]), r86_value)
    }
  }

private theorem exact_source  : (code 32 64).surfaceBody = slice body 436 4 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r86_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r86_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [192] "r86_lane" = some (fun i => i.1.val)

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

private abbrev seed (g : Nat) (s : State Word) := s.setReg "r86_group" .nat [] (fun _ => g)
private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r86_group" (.constNat 0) (.constNat 8) (.constNat 1) (workCode rows cols)] := rfl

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
    (in0 : 49152 ≤ limits (port_candidate_vto_copy_25)) (in1 : 98304 ≤ limits (port_candidate_vto_copy_26)) (out : 16384 ≤ limits (port_candidate_vbmm_6)) :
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
    ∃ t, Trace (model M) limits (slice body 436 4) s t := by
  let p := prepare M 32 64 s
  have initial : Trace (model M) limits (axesCode 32 64) s p.val :=
    ⟨p.property, prepare_safe M 32 64 s⟩
  have advance (g : Nat) (u : State Word) (live : g < 8) (h : Axes 32 64 u) :
      ∃ t, Trace (model M) limits (workCode 32 64) (seed g u) t ∧ Axes 32 64 t := by
    let t := work M 32 64 u g h
    exact ⟨t.val, ⟨t.property, work_safe M 32 64 u g h (by decide) (by decide) live (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
      keep_axes M 32 64 u g h⟩
  obtain ⟨t, ran, safe, _⟩ := local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.range_checked (model M) limits "r86_group"
    (workCode 32 64) 8 (fun _ u => Axes 32 64 u) advance 0 (by decide) p.val
    (prepared M 32 64 s)
  have all := pin (initial.concat (Trace.rangeStmt ran safe)) (partition 32 64).symm
  exact ⟨t, pin all (exact_source)⟩

#axiomsClean execute

end At436

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Matrix.At436

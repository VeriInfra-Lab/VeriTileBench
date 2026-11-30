import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At453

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


namespace At453

private def port_candidate_vto_copy_29  : RegionName := "candidate_vto_copy_29"
private def port_candidate_vto_copy_30  : RegionName := "candidate_vto_copy_30"
private def port_candidate_vmm_5  : RegionName := "candidate_vmm_5"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_29 := port_candidate_vto_copy_29
  let port_candidate_vto_copy_30 := port_candidate_vto_copy_30
  let port_candidate_vmm_5 := port_candidate_vmm_5
  triton {
    r88_row = tl.arange($(rows))
    r88_col = tl.arange($(cols))
    r88_lane = tl.arange($(512))
    r88_left = tl.load($(port_candidate_vto_copy_29) + ((((((r88_row[:, None] * $(512)) + r88_lane[None, :]) / $(16384)) % $(8)) * $(16384)) + (((((r88_row[:, None] * $(512)) + r88_lane[None, :]) / $(512)) % $(32)) * $(512)) + (((r88_row[:, None] * $(512)) + r88_lane[None, :]) % $(512))), dtype=tl.float32)
    r88_right = tl.load($(port_candidate_vto_copy_30) + (((((r88_lane[:, None] * $(64)) + r88_col[None, :]) % $(64)) * $(512)) + ((((r88_lane[:, None] * $(64)) + r88_col[None, :]) / $(64)) % $(512))), dtype=tl.float32)
    r88_value = tl.dot(r88_left, r88_right)
    r88_value = r88_value.to(tl.float32)
    tl.store($(port_candidate_vmm_5) + ((r88_row[:, None] * $(64)) + r88_col[None, :]), r88_value)
  }

private theorem exact_source  : (code 256 64).surfaceBody = slice body 453 8 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  (code rows cols).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r88_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r88_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [512] "r88_lane" = some (fun i => i.1.val)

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

private theorem partition (rows cols : Nat)  :
    (code rows cols).surfaceBody = axesCode rows cols ++ workCode rows cols := by
  exact (List.take_append_drop 3 _).symm

def work (M : Algebra Word) (rows cols : Nat)  (s : State Word) 
    (axes : Axes rows cols s) :
    {t : State Word // run (model M) (workCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [workCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, axes.row, axes.col, axes.reduction]
  try rfl

private theorem work_safe (M : Algebra Word) (rows cols : Nat)  (s : State Word) 
    (axes : Axes rows cols s) (rowsFit : rows ≤ 256) (colsFit : cols ≤ 64) 
    (in0 : 131072 ≤ limits (port_candidate_vto_copy_29)) (in1 : 32768 ≤ limits (port_candidate_vto_copy_30)) (out : 16384 ≤ limits (port_candidate_vmm_5)) :
    Safety.traceSafeList (model M) limits (workCode rows cols) s := by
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
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 453 8) s t := by
  let p := prepare M 256 64 s
  have initial : Trace (model M) limits (axesCode 256 64) s p.val :=
    ⟨p.property, prepare_safe M 256 64 s⟩
  have ready := prepared M 256 64 s
  let t := work M 256 64 p.val ready
  have traced : Trace (model M) limits (workCode 256 64) p.val t.val :=
    ⟨t.property, work_safe M 256 64 p.val ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 256 64).symm) (exact_source)⟩

#axiomsClean execute

end At453

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Matrix.At453

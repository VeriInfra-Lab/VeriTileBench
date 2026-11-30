import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceBridge.Matrix.QueryHead

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.original.surfaceBody
noncomputable abbrev limits := WitnessInput.bounds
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


namespace At668

private def port_vcat_9  : RegionName := "vcat_9"
private def port_vto_copy_2  : RegionName := "vto_copy_2"
private def port_vmm_8  : RegionName := "vmm_8"

private def code (rows cols : Nat)  : ComputeKernel :=
  let port_vcat_9 := port_vcat_9
  let port_vto_copy_2 := port_vto_copy_2
  let port_vmm_8 := port_vmm_8
  triton {
    r129_row = tl.arange($(rows))
    r129_col = tl.arange($(cols))
    r129_lane = tl.arange($(2048))
    r129_left = tl.load($(port_vcat_9) + ((((((((((r129_row[:, None] * $(2048)) + r129_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r129_row[:, None] * $(2048)) + r129_lane[None, :]) % $(2048))) / $(256)) % $(8)) * $(32768)) + (((((r129_row[:, None] * $(2048)) + r129_lane[None, :]) / $(2048)) % $(128)) * $(256)) + (((((((r129_row[:, None] * $(2048)) + r129_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r129_row[:, None] * $(2048)) + r129_lane[None, :]) % $(2048))) % $(256))), dtype=tl.bfloat16)
    r129_right = tl.load($(port_vto_copy_2) + (((r129_lane[:, None] % $(2048)) * $(256)) + (r129_col[None, :] % $(256))), dtype=tl.bfloat16)
    r129_value = tl.dot(r129_left, r129_right)
    r129_value = r129_value.to(tl.bfloat16)
    tl.store($(port_vmm_8) + ((r129_row[:, None] * $(256)) + r129_col[None, :]), r129_value)
  }

private theorem exact_source  : (code 128 256).surfaceBody = slice body 668 8 := by
  rfl

private abbrev axesCode (rows cols : Nat)  := (code rows cols).surfaceBody.take 3

private def workCode (rows cols : Nat)  : List ComputeStmt :=
  (code rows cols).surfaceBody.drop 3

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r129_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r129_col" = some (fun i => i.1.val)
  reduction : s.regs .nat [2048] "r129_lane" = some (fun i => i.1.val)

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
    (axes : Axes rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 256) 
    (in0 : 262144 ≤ limits (port_vcat_9)) (in1 : 524288 ≤ limits (port_vto_copy_2)) (out : 32768 ≤ limits (port_vmm_8)) :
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
    ∃ t, Trace (model M) limits (slice body 668 8) s t := by
  let p := prepare M 128 256 s
  have initial : Trace (model M) limits (axesCode 128 256) s p.val :=
    ⟨p.property, prepare_safe M 128 256 s⟩
  have ready := prepared M 128 256 s
  let t := work M 128 256 p.val ready
  have traced : Trace (model M) limits (workCode 128 256) p.val t.val :=
    ⟨t.property, work_safe M 128 256 p.val ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val, pin (pin (initial.concat traced) (partition 128 256).symm) (exact_source)⟩

#axiomsClean execute

end At668

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceBridge.Matrix.QueryHead

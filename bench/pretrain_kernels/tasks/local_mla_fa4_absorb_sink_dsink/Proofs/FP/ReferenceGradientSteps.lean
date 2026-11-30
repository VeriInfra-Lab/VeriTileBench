import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (reduceIndex)
open VeriTile.Triton.FP.NonAbsorbWideScore (model sum_fp32 sum_real)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

abbrev backend (rest : Algebra Word) := model (withBf16Sums rest)

inductive Stage where
  | differentiate
  | narrow
  | sum
  | store

structure Layout where
  offset : Nat
  count : Nat
  rows : Nat
  left : RegionName
  leftSize : Nat
  right : RegionName
  rightSize : Nat
  output : RegionName

def layout : Stage → Layout
  | .differentiate => ⟨350, 10, 264192, "vsoftmax", 264192, "vto_copy_25", 264192, "vsoftmax_backward_data"⟩
  | .narrow => ⟨360, 5, 264192, "vsoftmax_backward_data", 264192, "", 0, "vto_copy_26"⟩
  | .sum => ⟨365, 6, 8, "vto_copy_26", 264192, "", 0, "vsum_1"⟩
  | .store => ⟨371, 4, 8, "vsum_1", 8, "", 0, "out"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vto_copy_25_ptr : RegionName := "vto_copy_25"
  let vto_copy_26_ptr : RegionName := "vto_copy_26"
  match stage with
  | .differentiate => triton {
      r66_z = tl.arange($(rows))
      r66_lane = tl.arange($(129))
      r66_row_values = tl.load($(vsoftmax_ptr) + ((((r66_z[:, None] / $(132096)) % $(2)) * $(132096)) + (((r66_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r66_z[:, None] / $(129)) % $(128)) * $(129)) + (r66_lane[None, :] % $(129))), dtype=tl.float32)
      r66_row_grad = tl.load($(vto_copy_25_ptr) + ((((r66_z[:, None] / $(132096)) % $(2)) * $(132096)) + (((r66_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r66_z[:, None] / $(129)) % $(128)) * $(129)) + (r66_lane[None, :] % $(129))), dtype=tl.float32)
      r66_weighted = r66_row_grad * r66_row_values
      r66_dot_grad = tl.sum(r66_weighted, axis=1)
      r66_value = (tl.load($(vto_copy_25_ptr) + ((((r66_z / $(132096)) % $(2)) * $(132096)) + (((r66_z / $(16512)) % $(8)) * $(16512)) + (((r66_z / $(129)) % $(128)) * $(129)) + (r66_z % $(129))), dtype=tl.float32) - r66_dot_grad) * tl.load($(vsoftmax_ptr) + ((((r66_z / $(132096)) % $(2)) * $(132096)) + (((r66_z / $(16512)) % $(8)) * $(16512)) + (((r66_z / $(129)) % $(128)) * $(129)) + (r66_z % $(129))), dtype=tl.float32)
      r66_value = r66_value.to(tl.float32)
      r66_value = tl.broadcast_to(r66_value, [$(rows)])
      tl.store($(vsoftmax_backward_data_ptr) + r66_z, r66_value)
    }
  | .narrow => triton {
      r67_z = tl.arange($(rows))
      r67_value = tl.load($(vsoftmax_backward_data_ptr) + ((((r67_z / $(132096)) % $(2)) * $(132096)) + (((r67_z / $(16512)) % $(8)) * $(16512)) + (((r67_z / $(129)) % $(128)) * $(129)) + (r67_z % $(129))), dtype=tl.float32)
      r67_value = r67_value.to(tl.bfloat16)
      r67_value = tl.broadcast_to(r67_value, [$(rows)])
      tl.store($(vto_copy_26_ptr) + r67_z, r67_value)
    }
  | .sum => triton {
      r68_z = tl.arange($(rows))
      r68_lane = tl.arange($(256))
      r68_value = tl.sum(tl.load($(vto_copy_26_ptr) + ((((r68_lane[None, :] / $(128)) % $(2)) * $(132096)) + (r68_z[:, None] * $(16512)) + ((r68_lane[None, :] % $(128)) * $(129)) + $(128)), dtype=tl.bfloat16), axis=1)
      r68_value = r68_value.to(tl.bfloat16)
      r68_value = tl.broadcast_to(r68_value, [$(rows)])
      tl.store($(vsum_1_ptr) + r68_z, r68_value)
    }
  | .store => triton {
      z = tl.arange($(rows))
      value = tl.load($(vsum_1_ptr) + z, dtype=tl.bfloat16)
      value = tl.broadcast_to(value, [$(rows)])
      tl.store($(out_ptr) + z, value)
    }

theorem source (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((SourceLayout.original.drop (layout stage).offset).take (layout stage).count) := by
  cases stage <;> rfl

theorem sum_bf16 (rest : Algebra Word) (p : Option ComputeDType) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (v : Values Word .bf16 shape) :
    (backend rest).reduceSumTyped p .bf16 ax keep v =
      some (fun out => store16 ((List.finRange (TileShape.axisDim shape ax)).foldl
        (fun acc lane => FP.add .ieeeValue acc (v (reduceIndex ax keep out lane)).bf) plus16)) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
       sum_fp32, sum_real, sum_bf16]
     try rfl)

theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) (limits : RegionName → Nat)
    (fits : rows ≤ (layout stage).rows)
    (left : (layout stage).leftSize ≤ limits (layout stage).left)
    (right : (layout stage).rightSize ≤ limits (layout stage).right)
    (write : rows ≤ limits (layout stage).output) :
    Safety.traceSafeList (backend rest) limits (code rows stage).surfaceBody s := by
  cases stage <;> simp only [layout] at fits left right write
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      sum_fp32, sum_real, sum_bf16, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro i
    try intro j
    try have inside := i.isLt
    try have lane := j.isLt
    first
    | exact inside.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ left
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (stage : Stage) (s : State Word) :
    Trace (backend rest) BufferBounds.bounds
      ((SourceLayout.original.drop (layout stage).offset).take (layout stage).count) s
      (evaluate rest (layout stage).rows stage s).val := by
  rw [← source stage]
  exact ⟨(evaluate ..).property,
    safe rest (layout stage).rows stage s BufferBounds.bounds (Nat.le_refl _)
      (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
      (by cases stage <;> decide +kernel)⟩

#axiomsClean source
#axiomsClean sum_bf16
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps

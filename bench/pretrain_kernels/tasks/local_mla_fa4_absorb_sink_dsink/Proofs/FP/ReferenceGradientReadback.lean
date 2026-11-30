import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | expand
  | widen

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
  | .expand => ⟨340, 5, 264192, "vbmm_2", 262144, "", 0, "vslice_backward"⟩
  | .widen => ⟨345, 5, 264192, "vslice_backward", 264192, "", 0, "vto_copy_25"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vto_copy_25_ptr : RegionName := "vto_copy_25"
  match stage with
  | .expand => triton {
      r64_z = tl.arange($(rows))
      r64_value = tl.where((((r64_z % $(129)) >= $(0)) & ((r64_z % $(129)) < $(128)) & (((r64_z % $(129)) - $(0)) % $(1) == $(0))), tl.load($(vbmm_2_ptr) + ((((((((r64_z / $(132096)) % $(2)) * $(131072)) + (((r64_z / $(16512)) % $(8)) * $(16384)) + (((r64_z / $(129)) % $(128)) * $(128)) + ((r64_z % $(129)) - $(0))) / $(16384)) % $(16)) * $(16384)) + (((((((r64_z / $(132096)) % $(2)) * $(131072)) + (((r64_z / $(16512)) % $(8)) * $(16384)) + (((r64_z / $(129)) % $(128)) * $(128)) + ((r64_z % $(129)) - $(0))) / $(128)) % $(128)) * $(128)) + (((((r64_z / $(132096)) % $(2)) * $(131072)) + (((r64_z / $(16512)) % $(8)) * $(16384)) + (((r64_z / $(129)) % $(128)) * $(128)) + ((r64_z % $(129)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
      r64_value = r64_value.to(tl.bfloat16)
      r64_value = tl.broadcast_to(r64_value, [$(rows)])
      tl.store($(vslice_backward_ptr) + r64_z, r64_value)
    }
  | .widen => triton {
      r65_z = tl.arange($(rows))
      r65_value = tl.load($(vslice_backward_ptr) + ((((r65_z / $(132096)) % $(2)) * $(132096)) + (((r65_z / $(16512)) % $(8)) * $(16512)) + (((r65_z / $(129)) % $(128)) * $(129)) + (r65_z % $(129))), dtype=tl.bfloat16)
      r65_value = r65_value.to(tl.float32)
      r65_value = tl.broadcast_to(r65_value, [$(rows)])
      tl.store($(vto_copy_25_ptr) + r65_z, r65_value)
    }

theorem source (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((SourceLayout.original.drop (layout stage).offset).take (layout stage).count) := by
  cases stage <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (model rest) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) (limits : RegionName → Nat)
    (fits : rows ≤ (layout stage).rows)
    (left : (layout stage).leftSize ≤ limits (layout stage).left)
    (right : (layout stage).rightSize ≤ limits (layout stage).right)
    (write : rows ≤ limits (layout stage).output) :
    Safety.traceSafeList (model rest) limits (code rows stage).surfaceBody s := by
  cases stage <;> simp only [layout] at fits left right write
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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
    Trace (model rest) BufferBounds.bounds
      ((SourceLayout.original.drop (layout stage).offset).take (layout stage).count) s
      (evaluate rest (layout stage).rows stage s).val := by
  rw [← source stage]
  exact ⟨(evaluate ..).property,
    safe rest (layout stage).rows stage s BufferBounds.bounds (Nat.le_refl _)
      (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
      (by cases stage <;> decide +kernel)⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientReadback

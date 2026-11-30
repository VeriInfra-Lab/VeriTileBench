import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.NaNGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceSoftmaxAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf sum_fp32 sum_real read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.NaNGradient (nan_probability narrowed)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev nan32 := fp (FP.Value.qNaN .fp32)
private abbrev nan16 := bf (FP.Value.qNaN .bf16)

private inductive Stage
  | derivative | cast

private def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let vsoftmax : RegionName := "vsoftmax"
  let vto_copy_24 : RegionName := "vto_copy_24"
  let vsoftmax_backward_data : RegionName := "vsoftmax_backward_data"
  let vto_copy_25 : RegionName := "vto_copy_25"
  match stage with
  | .derivative => triton {
      r84_z = tl.arange($(rows))
      r84_lane = tl.arange($(128))
      r84_row_values = tl.load($(vsoftmax) + ((((r84_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r84_z[:, None] / $(128)) % $(128)) * $(128)) + (r84_lane[None, :] % $(128))), dtype=tl.float32)
      r84_row_grad = tl.load($(vto_copy_24) + ((((r84_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r84_z[:, None] / $(128)) % $(128)) * $(128)) + (r84_lane[None, :] % $(128))), dtype=tl.float32)
      r84_weighted = r84_row_grad * r84_row_values
      r84_dot_grad = tl.sum(r84_weighted, axis=1)
      r84_value = (tl.load($(vto_copy_24) + ((((r84_z / $(16384)) % $(8)) * $(16384)) + (((r84_z / $(128)) % $(128)) * $(128)) + (r84_z % $(128))), dtype=tl.float32) - r84_dot_grad) * tl.load($(vsoftmax) + ((((r84_z / $(16384)) % $(8)) * $(16384)) + (((r84_z / $(128)) % $(128)) * $(128)) + (r84_z % $(128))), dtype=tl.float32)
      r84_value = r84_value.to(tl.float32)
      r84_value = tl.broadcast_to(r84_value, [$(rows)])
      tl.store($(vsoftmax_backward_data) + r84_z, r84_value)
    }
  | .cast => triton {
      r85_z = tl.arange($(rows))
      r85_value = tl.load($(vsoftmax_backward_data) + ((((r85_z / $(16384)) % $(8)) * $(16384)) + (((r85_z / $(128)) % $(128)) * $(128)) + (r85_z % $(128))), dtype=tl.float32)
      r85_value = r85_value.to(tl.bfloat16)
      r85_value = tl.broadcast_to(r85_value, [$(rows)])
      tl.store($(vto_copy_25) + r85_z, r85_value)
    }

private def input : Stage → RegionName
  | .derivative => "vsoftmax"
  | .cast => "vsoftmax_backward_data"

private def output : Stage → RegionName
  | .derivative => "vsoftmax_backward_data"
  | .cast => "vto_copy_25"

private def observed : Stage → Cell Word
  | .derivative => nan32
  | .cast => nan16

private theorem source :
    (code 131072 .derivative).surfaceBody ++ (code 131072 .cast).surfaceBody =
      (Kernels.original.surfaceBody.drop 432).take 15 := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (backend rest) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
       Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
       integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real]
     try rfl)

private theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) (b : RegionName → Nat)
    (readFit : 131072 ≤ b (input stage))
    (gradFit : 131072 ≤ b "vto_copy_24") (storeFit : rows ≤ b (output stage)) :
    Safety.traceSafeList (backend rest) b (code rows stage).surfaceBody s := by
  cases stage <;> simp only [input, output] at readFit storeFit
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim,
      ofFloat, toFloat, sum_fp32, sum_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
    repeat' constructor
    all_goals
      try intro i
      try intro lane
      first
      | exact i.isLt.trans_le storeFit
      | exact Nat.lt_of_lt_of_le (by omega) readFit
      | exact Nat.lt_of_lt_of_le (by omega) gradFit

private theorem first (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (live : 0 < rows) (present : s.mem (input stage) 0 = nan32) :
    (evaluate rest rows stage s).val.mem (output stage) 0 = observed stage := by
  have offset : 0 / 16384 % 8 * 16384 +
      0 / 128 % 128 * 128 + 0 % 128 = 0 := by decide
  cases stage <;> simp only [input, output, observed, evaluate] at present ⊢
  all_goals
    rw [dense_at rows _ _ _ 0 live]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
      Fin.val_mk, canonical_fp32_load]
    rw [offset, present, read_fp]
  · exact congrArg fp (nan_probability _ _)
  · exact congrArg bf narrowed

attribute [local irreducible] evaluate in
private theorem execute_at (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (live : 0 < rows) (fits : rows ≤ limits (output stage)) (present : s.mem (input stage) 0 = nan32) :
    ∃ t, Trace (backend rest) limits (code rows stage).surfaceBody s t ∧
      t.mem (output stage) 0 = observed stage := by
  let t := evaluate rest rows stage s
  have readFit : 131072 ≤ limits (input stage) := by cases stage <;> decide +kernel
  exact ⟨t.val, ⟨t.property, safe rest rows stage s limits readFit (by decide +kernel) fits⟩,
    first rest rows stage s live present⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (present : s.mem "vsoftmax" 0 = nan32) :
    ∃ t, Trace (backend rest) limits ((Kernels.original.surfaceBody.drop 432).take 15) s t ∧
      t.mem "vto_copy_25" 0 = nan16 := by
  obtain ⟨a, deriv, nan⟩ := execute_at rest 131072 .derivative s (by decide) (by decide +kernel) present
  obtain ⟨t, castRun, result⟩ := execute_at rest 131072 .cast a (by decide) (by decide +kernel) nan
  exact ⟨t, pin (deriv.concat castRun) source, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceSoftmaxAdjoint

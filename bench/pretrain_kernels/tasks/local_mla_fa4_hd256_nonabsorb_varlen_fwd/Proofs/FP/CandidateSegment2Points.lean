import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateSegment2Points

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model sum_fp32 sum_real max_fp32 max_real)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | packQuery
  | packKey
  | scale
  | positions
  | relative
  | causal
  | mask
  | softmax
  | narrow

structure Layout where
  offset : Nat
  length : Nat
  rows : Nat
  left : RegionName
  leftSize : Nat
  right : RegionName
  rightSize : Nat
  output : RegionName

def layout : Stage → Layout
  | .packQuery => ⟨394, 5, 32768, "candidate_vcat_6", 262144, "", 0, "candidate_vto_copy_25"⟩
  | .packKey => ⟨399, 5, 32768, "candidate_vcat_7", 262144, "", 0, "candidate_vto_copy_26"⟩
  | .scale => ⟨408, 5, 2048, "candidate_vbmm_4", 2048, "", 0, "candidate_vmul_22"⟩
  | .positions => ⟨413, 4, 16, "", 0, "", 0, "candidate_vadd_7"⟩
  | .relative => ⟨417, 4, 16, "candidate_vadd_7", 16, "", 0, "candidate_vsub_7"⟩
  | .causal => ⟨421, 4, 256, "candidate_vsub_7", 16, "", 0, "candidate_vgt_1"⟩
  | .mask => ⟨425, 5, 2048, "candidate_vgt_1", 256, "candidate_vmul_22", 2048, "candidate_vmasked_fill_1"⟩
  | .softmax => ⟨430, 11, 2048, "candidate_vmasked_fill_1", 2048, "", 0, "candidate_vsoftmax_1"⟩
  | .narrow => ⟨441, 5, 2048, "candidate_vsoftmax_1", 2048, "", 0, "candidate_vto_copy_27"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vgt_1_ptr : RegionName := "candidate_vgt_1"
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  let candidate_vsub_7_ptr : RegionName := "candidate_vsub_7"
  let candidate_vto_copy_25_ptr : RegionName := "candidate_vto_copy_25"
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  match stage with
  | .packQuery => triton {
      r77_z = tl.arange($(rows))
      r77_value = tl.load($(candidate_vcat_6_ptr) + ((((r77_z / $(256)) % $(16)) * $(2048)) + (((r77_z / $(4096)) % $(8)) * $(256)) + (r77_z % $(256)) + $(98304)), dtype=tl.bfloat16)
      r77_value = r77_value.to(tl.float32)
      r77_value = tl.broadcast_to(r77_value, [$(rows)])
      tl.store($(candidate_vto_copy_25_ptr) + r77_z, r77_value)
    }
  | .packKey => triton {
      r78_z = tl.arange($(rows))
      r78_value = tl.load($(candidate_vcat_7_ptr) + ((((r78_z / $(256)) % $(16)) * $(2048)) + (((r78_z / $(4096)) % $(8)) * $(256)) + (r78_z % $(256)) + $(98304)), dtype=tl.bfloat16)
      r78_value = r78_value.to(tl.float32)
      r78_value = tl.broadcast_to(r78_value, [$(rows)])
      tl.store($(candidate_vto_copy_26_ptr) + r78_z, r78_value)
    }
  | .scale => triton {
      r80_z = tl.arange($(rows))
      r80_value = (tl.load($(candidate_vbmm_4_ptr) + ((((r80_z / $(256)) % $(8)) * $(256)) + (((r80_z / $(16)) % $(16)) * $(16)) + (r80_z % $(16))), dtype=tl.float32) * 0.0625)
      r80_value = r80_value.to(tl.float32)
      r80_value = tl.broadcast_to(r80_value, [$(rows)])
      tl.store($(candidate_vmul_22_ptr) + r80_z, r80_value)
    }
  | .positions => triton {
      r81_z = tl.arange($(rows))
      r81_value = (tl.cast(r81_z, tl.int64) + tl.full([], $(16), dtype=tl.int64))
      r81_value = tl.broadcast_to(r81_value, [$(rows)])
      tl.store($(candidate_vadd_7_ptr) + r81_z, r81_value)
    }
  | .relative => triton {
      r82_z = tl.arange($(rows))
      r82_value = (tl.load($(candidate_vadd_7_ptr) + r82_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
      r82_value = tl.broadcast_to(r82_value, [$(rows)])
      tl.store($(candidate_vsub_7_ptr) + r82_z, r82_value)
    }
  | .causal => triton {
      r83_z = tl.arange($(rows))
      r83_value = (tl.cast((r83_z % $(16)), tl.int64) > tl.load($(candidate_vsub_7_ptr) + ((r83_z / $(16)) % $(16)), dtype=tl.int64))
      r83_value = tl.broadcast_to(r83_value, [$(rows)])
      tl.store($(candidate_vgt_1_ptr) + r83_z, r83_value)
    }
  | .mask => triton {
      r84_z = tl.arange($(rows))
      r84_value = tl.where(tl.load($(candidate_vgt_1_ptr) + ((((r84_z / $(16)) % $(16)) * $(16)) + (r84_z % $(16))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_22_ptr) + ((((r84_z / $(256)) % $(8)) * $(256)) + (((r84_z / $(16)) % $(16)) * $(16)) + (r84_z % $(16))), dtype=tl.float32))
      r84_value = r84_value.to(tl.float32)
      r84_value = tl.broadcast_to(r84_value, [$(rows)])
      tl.store($(candidate_vmasked_fill_1_ptr) + r84_z, r84_value)
    }
  | .softmax => triton {
      r85_z = tl.arange($(rows))
      r85_lane = tl.arange($(16))
      r85_row_values = tl.load($(candidate_vmasked_fill_1_ptr) + ((((r85_z[:, None] / $(256)) % $(8)) * $(256)) + (((r85_z[:, None] / $(16)) % $(16)) * $(16)) + (r85_lane[None, :] % $(16))), dtype=tl.float32)
      r85_maximum = tl.max(r85_row_values, axis=1, keep_dims=true)
      r85_weights = tl.exp(r85_row_values - r85_maximum)
      r85_total = tl.sum(r85_weights, axis=1)
      r85_maximum = tl.max(r85_row_values, axis=1)
      r85_value = tl.exp(tl.load($(candidate_vmasked_fill_1_ptr) + ((((r85_z / $(256)) % $(8)) * $(256)) + (((r85_z / $(16)) % $(16)) * $(16)) + (r85_z % $(16))), dtype=tl.float32) - r85_maximum) / r85_total
      r85_value = r85_value.to(tl.float32)
      r85_value = tl.broadcast_to(r85_value, [$(rows)])
      tl.store($(candidate_vsoftmax_1_ptr) + r85_z, r85_value)
    }
  | .narrow => triton {
      r86_z = tl.arange($(rows))
      r86_value = tl.load($(candidate_vsoftmax_1_ptr) + ((((r86_z / $(256)) % $(8)) * $(256)) + (((r86_z / $(16)) % $(16)) * $(16)) + (r86_z % $(16))), dtype=tl.float32)
      r86_value = r86_value.to(tl.bfloat16)
      r86_value = tl.broadcast_to(r86_value, [$(rows)])
      tl.store($(candidate_vto_copy_27_ptr) + r86_z, r86_value)
    }

theorem source (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((Kernels.candidate.surfaceBody).drop (layout stage).offset).take (layout stage).length := by
  cases stage <;> rfl

def evaluate (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (model M) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
       sum_fp32, sum_real, max_fp32, max_real]
     try rfl)

theorem safe (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) (limits : RegionName → Nat)
    (fits : rows ≤ (layout stage).rows)
    (left : (layout stage).leftSize ≤ limits (layout stage).left)
    (right : (layout stage).rightSize ≤ limits (layout stage).right)
    (write : rows ≤ limits (layout stage).output) :
    Safety.traceSafeList (model M) limits (code rows stage).surfaceBody s := by
  cases stage <;> simp only [layout] at fits left right write
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      sum_fp32, sum_real, max_fp32, max_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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
    | apply Nat.lt_of_lt_of_le _ left
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | apply Nat.lt_of_lt_of_le _ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word) (stage : Stage) (s : State Word) :
    ∃ t, Trace (model M) ProjectionPrefix.bounds
      ((Kernels.candidate.surfaceBody).drop (layout stage).offset |>.take (layout stage).length) s t := by
  let evaluated := evaluate M (layout stage).rows stage s
  have ran : Trace (model M) ProjectionPrefix.bounds (code (layout stage).rows stage).surfaceBody s evaluated.val :=
    ⟨evaluated.property, safe M (layout stage).rows stage s ProjectionPrefix.bounds (Nat.le_refl _)
      (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
      (by cases stage <;> decide +kernel)⟩
  exact ⟨evaluated.val, pin ran (source stage)⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateSegment2Points

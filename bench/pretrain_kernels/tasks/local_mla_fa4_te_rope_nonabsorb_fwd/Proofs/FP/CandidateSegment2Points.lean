import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateSegment2Points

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
  | .packQuery => ⟨375, 5, 196608, "candidate_vcat_2", 393216, "", 0, "candidate_vto_copy_31"⟩
  | .packKey => ⟨380, 5, 196608, "candidate_vcat_3", 393216, "", 0, "candidate_vto_copy_32"⟩
  | .scale => ⟨389, 5, 131072, "candidate_vbmm_6", 131072, "", 0, "candidate_vmul_24"⟩
  | .positions => ⟨394, 4, 128, "", 0, "", 0, "candidate_vadd_7"⟩
  | .relative => ⟨398, 4, 128, "candidate_vadd_7", 128, "", 0, "candidate_vsub_1"⟩
  | .causal => ⟨402, 4, 16384, "candidate_vsub_1", 128, "", 0, "candidate_vgt_1"⟩
  | .mask => ⟨406, 5, 131072, "candidate_vgt_1", 16384, "candidate_vmul_24", 131072, "candidate_vmasked_fill_3"⟩
  | .softmax => ⟨411, 11, 131072, "candidate_vmasked_fill_3", 131072, "", 0, "candidate_vsoftmax_1"⟩
  | .narrow => ⟨422, 5, 131072, "candidate_vsoftmax_1", 131072, "", 0, "candidate_vto_copy_33"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vgt_1_ptr : RegionName := "candidate_vgt_1"
  let candidate_vmasked_fill_3_ptr : RegionName := "candidate_vmasked_fill_3"
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  let candidate_vto_copy_33_ptr : RegionName := "candidate_vto_copy_33"
  match stage with
  | .packQuery => triton {
      r73_z = tl.arange($(rows))
      r73_value = tl.load($(candidate_vcat_2_ptr) + ((((r73_z / $(192)) % $(128)) * $(1536)) + (((r73_z / $(24576)) % $(8)) * $(192)) + (r73_z % $(192)) + $(196608)), dtype=tl.bfloat16)
      r73_value = r73_value.to(tl.float32)
      r73_value = tl.broadcast_to(r73_value, [$(rows)])
      tl.store($(candidate_vto_copy_31_ptr) + r73_z, r73_value)
    }
  | .packKey => triton {
      r74_z = tl.arange($(rows))
      r74_value = tl.load($(candidate_vcat_3_ptr) + ((((r74_z / $(192)) % $(128)) * $(1536)) + (((r74_z / $(24576)) % $(8)) * $(192)) + (r74_z % $(192)) + $(196608)), dtype=tl.bfloat16)
      r74_value = r74_value.to(tl.float32)
      r74_value = tl.broadcast_to(r74_value, [$(rows)])
      tl.store($(candidate_vto_copy_32_ptr) + r74_z, r74_value)
    }
  | .scale => triton {
      r76_z = tl.arange($(rows))
      r76_value = (tl.load($(candidate_vbmm_6_ptr) + ((((r76_z / $(16384)) % $(8)) * $(16384)) + (((r76_z / $(128)) % $(128)) * $(128)) + (r76_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
      r76_value = r76_value.to(tl.float32)
      r76_value = tl.broadcast_to(r76_value, [$(rows)])
      tl.store($(candidate_vmul_24_ptr) + r76_z, r76_value)
    }
  | .positions => triton {
      r77_z = tl.arange($(rows))
      r77_value = (tl.cast(r77_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
      r77_value = tl.broadcast_to(r77_value, [$(rows)])
      tl.store($(candidate_vadd_7_ptr) + r77_z, r77_value)
    }
  | .relative => triton {
      r78_z = tl.arange($(rows))
      r78_value = (tl.load($(candidate_vadd_7_ptr) + r78_z, dtype=tl.int64) - tl.full([], $(128), dtype=tl.int64))
      r78_value = tl.broadcast_to(r78_value, [$(rows)])
      tl.store($(candidate_vsub_1_ptr) + r78_z, r78_value)
    }
  | .causal => triton {
      r79_z = tl.arange($(rows))
      r79_value = (tl.cast((r79_z % $(128)), tl.int64) > tl.load($(candidate_vsub_1_ptr) + ((r79_z / $(128)) % $(128)), dtype=tl.int64))
      r79_value = tl.broadcast_to(r79_value, [$(rows)])
      tl.store($(candidate_vgt_1_ptr) + r79_z, r79_value)
    }
  | .mask => triton {
      r80_z = tl.arange($(rows))
      r80_value = tl.where(tl.load($(candidate_vgt_1_ptr) + ((((r80_z / $(128)) % $(128)) * $(128)) + (r80_z % $(128))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_24_ptr) + ((((r80_z / $(16384)) % $(8)) * $(16384)) + (((r80_z / $(128)) % $(128)) * $(128)) + (r80_z % $(128))), dtype=tl.float32))
      r80_value = r80_value.to(tl.float32)
      r80_value = tl.broadcast_to(r80_value, [$(rows)])
      tl.store($(candidate_vmasked_fill_3_ptr) + r80_z, r80_value)
    }
  | .softmax => triton {
      r81_z = tl.arange($(rows))
      r81_lane = tl.arange($(128))
      r81_row_values = tl.load($(candidate_vmasked_fill_3_ptr) + ((((r81_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r81_z[:, None] / $(128)) % $(128)) * $(128)) + (r81_lane[None, :] % $(128))), dtype=tl.float32)
      r81_maximum = tl.max(r81_row_values, axis=1, keep_dims=true)
      r81_weights = tl.exp(r81_row_values - r81_maximum)
      r81_total = tl.sum(r81_weights, axis=1)
      r81_maximum = tl.max(r81_row_values, axis=1)
      r81_value = tl.exp(tl.load($(candidate_vmasked_fill_3_ptr) + ((((r81_z / $(16384)) % $(8)) * $(16384)) + (((r81_z / $(128)) % $(128)) * $(128)) + (r81_z % $(128))), dtype=tl.float32) - r81_maximum) / r81_total
      r81_value = r81_value.to(tl.float32)
      r81_value = tl.broadcast_to(r81_value, [$(rows)])
      tl.store($(candidate_vsoftmax_1_ptr) + r81_z, r81_value)
    }
  | .narrow => triton {
      r82_z = tl.arange($(rows))
      r82_value = tl.load($(candidate_vsoftmax_1_ptr) + ((((r82_z / $(16384)) % $(8)) * $(16384)) + (((r82_z / $(128)) % $(128)) * $(128)) + (r82_z % $(128))), dtype=tl.float32)
      r82_value = r82_value.to(tl.bfloat16)
      r82_value = tl.broadcast_to(r82_value, [$(rows)])
      tl.store($(candidate_vto_copy_33_ptr) + r82_z, r82_value)
    }

theorem source (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((SourceLayout.candidate).drop (layout stage).offset).take (layout stage).length := by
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

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (M : Algebra Word) (stage : Stage) (s : State Word) :
    ∃ t, Trace (model M) BufferBounds.bounds
      ((SourceLayout.candidate).drop (layout stage).offset |>.take (layout stage).length) s t := by
  let evaluated := evaluate M (layout stage).rows stage s
  have ran : Trace (model M) BufferBounds.bounds (code (layout stage).rows stage).surfaceBody s evaluated.val :=
    ⟨evaluated.property, safe M (layout stage).rows stage s BufferBounds.bounds (Nat.le_refl _)
      (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
      (by cases stage <;> decide +kernel)⟩
  exact ⟨evaluated.val, pin ran (source stage)⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateSegment2Points

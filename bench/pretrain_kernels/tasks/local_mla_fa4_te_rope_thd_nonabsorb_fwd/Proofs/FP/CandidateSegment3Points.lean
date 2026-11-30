import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateSegment3Points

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
  | .packQuery => ⟨441, 5, 98304, "candidate_vcat_7", 196608, "", 0, "candidate_vto_copy_34"⟩
  | .packKey => ⟨446, 5, 98304, "candidate_vcat_8", 196608, "", 0, "candidate_vto_copy_35"⟩
  | .scale => ⟨455, 5, 32768, "candidate_vbmm_8", 32768, "", 0, "candidate_vmul_25"⟩
  | .positions => ⟨460, 4, 64, "", 0, "", 0, "candidate_vadd_9"⟩
  | .relative => ⟨464, 4, 64, "candidate_vadd_9", 64, "", 0, "candidate_vsub_6"⟩
  | .causal => ⟨468, 4, 4096, "candidate_vsub_6", 64, "", 0, "candidate_vgt_2"⟩
  | .mask => ⟨472, 5, 32768, "candidate_vgt_2", 4096, "candidate_vmul_25", 32768, "candidate_vmasked_fill_2"⟩
  | .softmax => ⟨477, 11, 32768, "candidate_vmasked_fill_2", 32768, "", 0, "candidate_vsoftmax_2"⟩
  | .narrow => ⟨488, 5, 32768, "candidate_vsoftmax_2", 32768, "", 0, "candidate_vto_copy_36"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_9_ptr : RegionName := "candidate_vadd_9"
  let candidate_vbmm_8_ptr : RegionName := "candidate_vbmm_8"
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vcat_8_ptr : RegionName := "candidate_vcat_8"
  let candidate_vgt_2_ptr : RegionName := "candidate_vgt_2"
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  let candidate_vmul_25_ptr : RegionName := "candidate_vmul_25"
  let candidate_vsoftmax_2_ptr : RegionName := "candidate_vsoftmax_2"
  let candidate_vsub_6_ptr : RegionName := "candidate_vsub_6"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  let candidate_vto_copy_36_ptr : RegionName := "candidate_vto_copy_36"
  match stage with
  | .packQuery => triton {
      r86_z = tl.arange($(rows))
      r86_value = tl.load($(candidate_vcat_7_ptr) + ((((r86_z / $(192)) % $(64)) * $(1536)) + (((r86_z / $(12288)) % $(8)) * $(192)) + (r86_z % $(192)) + $(98304)), dtype=tl.bfloat16)
      r86_value = r86_value.to(tl.float32)
      r86_value = tl.broadcast_to(r86_value, [$(rows)])
      tl.store($(candidate_vto_copy_34_ptr) + r86_z, r86_value)
    }
  | .packKey => triton {
      r87_z = tl.arange($(rows))
      r87_value = tl.load($(candidate_vcat_8_ptr) + ((((r87_z / $(192)) % $(64)) * $(1536)) + (((r87_z / $(12288)) % $(8)) * $(192)) + (r87_z % $(192)) + $(98304)), dtype=tl.bfloat16)
      r87_value = r87_value.to(tl.float32)
      r87_value = tl.broadcast_to(r87_value, [$(rows)])
      tl.store($(candidate_vto_copy_35_ptr) + r87_z, r87_value)
    }
  | .scale => triton {
      r89_z = tl.arange($(rows))
      r89_value = (tl.load($(candidate_vbmm_8_ptr) + ((((r89_z / $(4096)) % $(8)) * $(4096)) + (((r89_z / $(64)) % $(64)) * $(64)) + (r89_z % $(64))), dtype=tl.float32) * 0.07216878364870322)
      r89_value = r89_value.to(tl.float32)
      r89_value = tl.broadcast_to(r89_value, [$(rows)])
      tl.store($(candidate_vmul_25_ptr) + r89_z, r89_value)
    }
  | .positions => triton {
      r90_z = tl.arange($(rows))
      r90_value = (tl.cast(r90_z, tl.int64) + tl.full([], $(64), dtype=tl.int64))
      r90_value = tl.broadcast_to(r90_value, [$(rows)])
      tl.store($(candidate_vadd_9_ptr) + r90_z, r90_value)
    }
  | .relative => triton {
      r91_z = tl.arange($(rows))
      r91_value = (tl.load($(candidate_vadd_9_ptr) + r91_z, dtype=tl.int64) - tl.full([], $(64), dtype=tl.int64))
      r91_value = tl.broadcast_to(r91_value, [$(rows)])
      tl.store($(candidate_vsub_6_ptr) + r91_z, r91_value)
    }
  | .causal => triton {
      r92_z = tl.arange($(rows))
      r92_value = (tl.cast((r92_z % $(64)), tl.int64) > tl.load($(candidate_vsub_6_ptr) + ((r92_z / $(64)) % $(64)), dtype=tl.int64))
      r92_value = tl.broadcast_to(r92_value, [$(rows)])
      tl.store($(candidate_vgt_2_ptr) + r92_z, r92_value)
    }
  | .mask => triton {
      r93_z = tl.arange($(rows))
      r93_value = tl.where(tl.load($(candidate_vgt_2_ptr) + ((((r93_z / $(64)) % $(64)) * $(64)) + (r93_z % $(64))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_25_ptr) + ((((r93_z / $(4096)) % $(8)) * $(4096)) + (((r93_z / $(64)) % $(64)) * $(64)) + (r93_z % $(64))), dtype=tl.float32))
      r93_value = r93_value.to(tl.float32)
      r93_value = tl.broadcast_to(r93_value, [$(rows)])
      tl.store($(candidate_vmasked_fill_2_ptr) + r93_z, r93_value)
    }
  | .softmax => triton {
      r94_z = tl.arange($(rows))
      r94_lane = tl.arange($(64))
      r94_row_values = tl.load($(candidate_vmasked_fill_2_ptr) + ((((r94_z[:, None] / $(4096)) % $(8)) * $(4096)) + (((r94_z[:, None] / $(64)) % $(64)) * $(64)) + (r94_lane[None, :] % $(64))), dtype=tl.float32)
      r94_maximum = tl.max(r94_row_values, axis=1, keep_dims=true)
      r94_weights = tl.exp(r94_row_values - r94_maximum)
      r94_total = tl.sum(r94_weights, axis=1)
      r94_maximum = tl.max(r94_row_values, axis=1)
      r94_value = tl.exp(tl.load($(candidate_vmasked_fill_2_ptr) + ((((r94_z / $(4096)) % $(8)) * $(4096)) + (((r94_z / $(64)) % $(64)) * $(64)) + (r94_z % $(64))), dtype=tl.float32) - r94_maximum) / r94_total
      r94_value = r94_value.to(tl.float32)
      r94_value = tl.broadcast_to(r94_value, [$(rows)])
      tl.store($(candidate_vsoftmax_2_ptr) + r94_z, r94_value)
    }
  | .narrow => triton {
      r95_z = tl.arange($(rows))
      r95_value = tl.load($(candidate_vsoftmax_2_ptr) + ((((r95_z / $(4096)) % $(8)) * $(4096)) + (((r95_z / $(64)) % $(64)) * $(64)) + (r95_z % $(64))), dtype=tl.float32)
      r95_value = r95_value.to(tl.bfloat16)
      r95_value = tl.broadcast_to(r95_value, [$(rows)])
      tl.store($(candidate_vto_copy_36_ptr) + r95_z, r95_value)
    }

theorem source (shifted : Bool) (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((SourceLayout.candidateBody shifted).drop (layout stage).offset).take (layout stage).length := by
  cases stage <;> cases shifted <;> rfl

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

attribute [local irreducible] evaluate SourceLayout.candidateBody in
theorem execute (M : Algebra Word) (shifted : Bool) (stage : Stage) (s : State Word) :
    ∃ t, Trace (model M) BufferBounds.bounds
      ((SourceLayout.candidateBody shifted).drop (layout stage).offset |>.take (layout stage).length) s t := by
  let evaluated := evaluate M (layout stage).rows stage s
  have ran : Trace (model M) BufferBounds.bounds (code (layout stage).rows stage).surfaceBody s evaluated.val :=
    ⟨evaluated.property, safe M (layout stage).rows stage s BufferBounds.bounds (Nat.le_refl _)
      (by cases stage <;> decide +kernel) (by cases stage <;> decide +kernel)
      (by cases stage <;> decide +kernel)⟩
  exact ⟨evaluated.val, pin ran (source shifted stage)⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateSegment3Points

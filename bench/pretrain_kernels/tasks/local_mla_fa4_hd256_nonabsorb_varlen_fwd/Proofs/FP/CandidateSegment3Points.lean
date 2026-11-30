import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateSegment3Points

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
  | .packQuery => ⟨450, 5, 131072, "candidate_vcat_6", 262144, "", 0, "candidate_vto_copy_28"⟩
  | .packKey => ⟨455, 5, 131072, "candidate_vcat_7", 262144, "", 0, "candidate_vto_copy_29"⟩
  | .scale => ⟨464, 5, 32768, "candidate_vbmm_6", 32768, "", 0, "candidate_vmul_23"⟩
  | .positions => ⟨469, 4, 64, "", 0, "", 0, "candidate_vadd_8"⟩
  | .relative => ⟨473, 4, 64, "candidate_vadd_8", 64, "", 0, "candidate_vsub_8"⟩
  | .causal => ⟨477, 4, 4096, "candidate_vsub_8", 64, "", 0, "candidate_vgt_2"⟩
  | .mask => ⟨481, 5, 32768, "candidate_vgt_2", 4096, "candidate_vmul_23", 32768, "candidate_vmasked_fill_2"⟩
  | .softmax => ⟨486, 11, 32768, "candidate_vmasked_fill_2", 32768, "", 0, "candidate_vsoftmax_2"⟩
  | .narrow => ⟨497, 5, 32768, "candidate_vsoftmax_2", 32768, "", 0, "candidate_vto_copy_30"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vgt_2_ptr : RegionName := "candidate_vgt_2"
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  let candidate_vmul_23_ptr : RegionName := "candidate_vmul_23"
  let candidate_vsoftmax_2_ptr : RegionName := "candidate_vsoftmax_2"
  let candidate_vsub_8_ptr : RegionName := "candidate_vsub_8"
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  match stage with
  | .packQuery => triton {
      r88_z = tl.arange($(rows))
      r88_value = tl.load($(candidate_vcat_6_ptr) + ((((r88_z / $(256)) % $(64)) * $(2048)) + (((r88_z / $(16384)) % $(8)) * $(256)) + (r88_z % $(256)) + $(131072)), dtype=tl.bfloat16)
      r88_value = r88_value.to(tl.float32)
      r88_value = tl.broadcast_to(r88_value, [$(rows)])
      tl.store($(candidate_vto_copy_28_ptr) + r88_z, r88_value)
    }
  | .packKey => triton {
      r89_z = tl.arange($(rows))
      r89_value = tl.load($(candidate_vcat_7_ptr) + ((((r89_z / $(256)) % $(64)) * $(2048)) + (((r89_z / $(16384)) % $(8)) * $(256)) + (r89_z % $(256)) + $(131072)), dtype=tl.bfloat16)
      r89_value = r89_value.to(tl.float32)
      r89_value = tl.broadcast_to(r89_value, [$(rows)])
      tl.store($(candidate_vto_copy_29_ptr) + r89_z, r89_value)
    }
  | .scale => triton {
      r91_z = tl.arange($(rows))
      r91_value = (tl.load($(candidate_vbmm_6_ptr) + ((((r91_z / $(4096)) % $(8)) * $(4096)) + (((r91_z / $(64)) % $(64)) * $(64)) + (r91_z % $(64))), dtype=tl.float32) * 0.0625)
      r91_value = r91_value.to(tl.float32)
      r91_value = tl.broadcast_to(r91_value, [$(rows)])
      tl.store($(candidate_vmul_23_ptr) + r91_z, r91_value)
    }
  | .positions => triton {
      r92_z = tl.arange($(rows))
      r92_value = (tl.cast(r92_z, tl.int64) + tl.full([], $(64), dtype=tl.int64))
      r92_value = tl.broadcast_to(r92_value, [$(rows)])
      tl.store($(candidate_vadd_8_ptr) + r92_z, r92_value)
    }
  | .relative => triton {
      r93_z = tl.arange($(rows))
      r93_value = (tl.load($(candidate_vadd_8_ptr) + r93_z, dtype=tl.int64) - tl.full([], $(64), dtype=tl.int64))
      r93_value = tl.broadcast_to(r93_value, [$(rows)])
      tl.store($(candidate_vsub_8_ptr) + r93_z, r93_value)
    }
  | .causal => triton {
      r94_z = tl.arange($(rows))
      r94_value = (tl.cast((r94_z % $(64)), tl.int64) > tl.load($(candidate_vsub_8_ptr) + ((r94_z / $(64)) % $(64)), dtype=tl.int64))
      r94_value = tl.broadcast_to(r94_value, [$(rows)])
      tl.store($(candidate_vgt_2_ptr) + r94_z, r94_value)
    }
  | .mask => triton {
      r95_z = tl.arange($(rows))
      r95_value = tl.where(tl.load($(candidate_vgt_2_ptr) + ((((r95_z / $(64)) % $(64)) * $(64)) + (r95_z % $(64))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_23_ptr) + ((((r95_z / $(4096)) % $(8)) * $(4096)) + (((r95_z / $(64)) % $(64)) * $(64)) + (r95_z % $(64))), dtype=tl.float32))
      r95_value = r95_value.to(tl.float32)
      r95_value = tl.broadcast_to(r95_value, [$(rows)])
      tl.store($(candidate_vmasked_fill_2_ptr) + r95_z, r95_value)
    }
  | .softmax => triton {
      r96_z = tl.arange($(rows))
      r96_lane = tl.arange($(64))
      r96_row_values = tl.load($(candidate_vmasked_fill_2_ptr) + ((((r96_z[:, None] / $(4096)) % $(8)) * $(4096)) + (((r96_z[:, None] / $(64)) % $(64)) * $(64)) + (r96_lane[None, :] % $(64))), dtype=tl.float32)
      r96_maximum = tl.max(r96_row_values, axis=1, keep_dims=true)
      r96_weights = tl.exp(r96_row_values - r96_maximum)
      r96_total = tl.sum(r96_weights, axis=1)
      r96_maximum = tl.max(r96_row_values, axis=1)
      r96_value = tl.exp(tl.load($(candidate_vmasked_fill_2_ptr) + ((((r96_z / $(4096)) % $(8)) * $(4096)) + (((r96_z / $(64)) % $(64)) * $(64)) + (r96_z % $(64))), dtype=tl.float32) - r96_maximum) / r96_total
      r96_value = r96_value.to(tl.float32)
      r96_value = tl.broadcast_to(r96_value, [$(rows)])
      tl.store($(candidate_vsoftmax_2_ptr) + r96_z, r96_value)
    }
  | .narrow => triton {
      r97_z = tl.arange($(rows))
      r97_value = tl.load($(candidate_vsoftmax_2_ptr) + ((((r97_z / $(4096)) % $(8)) * $(4096)) + (((r97_z / $(64)) % $(64)) * $(64)) + (r97_z % $(64))), dtype=tl.float32)
      r97_value = r97_value.to(tl.bfloat16)
      r97_value = tl.broadcast_to(r97_value, [$(rows)])
      tl.store($(candidate_vto_copy_30_ptr) + r97_z, r97_value)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateSegment3Points

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateSegment2Points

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
  | .packQuery => ⟨385, 5, 24576, "candidate_vcat_7", 196608, "", 0, "candidate_vto_copy_31"⟩
  | .packKey => ⟨390, 5, 24576, "candidate_vcat_8", 196608, "", 0, "candidate_vto_copy_32"⟩
  | .scale => ⟨399, 5, 2048, "candidate_vbmm_6", 2048, "", 0, "candidate_vmul_24"⟩
  | .positions => ⟨404, 4, 16, "", 0, "", 0, "candidate_vadd_8"⟩
  | .relative => ⟨408, 4, 16, "candidate_vadd_8", 16, "", 0, "candidate_vsub_5"⟩
  | .causal => ⟨412, 4, 256, "candidate_vsub_5", 16, "", 0, "candidate_vgt_1"⟩
  | .mask => ⟨416, 5, 2048, "candidate_vgt_1", 256, "candidate_vmul_24", 2048, "candidate_vmasked_fill_1"⟩
  | .softmax => ⟨421, 11, 2048, "candidate_vmasked_fill_1", 2048, "", 0, "candidate_vsoftmax_1"⟩
  | .narrow => ⟨432, 5, 2048, "candidate_vsoftmax_1", 2048, "", 0, "candidate_vto_copy_33"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vcat_7_ptr : RegionName := "candidate_vcat_7"
  let candidate_vcat_8_ptr : RegionName := "candidate_vcat_8"
  let candidate_vgt_1_ptr : RegionName := "candidate_vgt_1"
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  let candidate_vsub_5_ptr : RegionName := "candidate_vsub_5"
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  let candidate_vto_copy_33_ptr : RegionName := "candidate_vto_copy_33"
  match stage with
  | .packQuery => triton {
      r75_z = tl.arange($(rows))
      r75_value = tl.load($(candidate_vcat_7_ptr) + ((((r75_z / $(192)) % $(16)) * $(1536)) + (((r75_z / $(3072)) % $(8)) * $(192)) + (r75_z % $(192)) + $(73728)), dtype=tl.bfloat16)
      r75_value = r75_value.to(tl.float32)
      r75_value = tl.broadcast_to(r75_value, [$(rows)])
      tl.store($(candidate_vto_copy_31_ptr) + r75_z, r75_value)
    }
  | .packKey => triton {
      r76_z = tl.arange($(rows))
      r76_value = tl.load($(candidate_vcat_8_ptr) + ((((r76_z / $(192)) % $(16)) * $(1536)) + (((r76_z / $(3072)) % $(8)) * $(192)) + (r76_z % $(192)) + $(73728)), dtype=tl.bfloat16)
      r76_value = r76_value.to(tl.float32)
      r76_value = tl.broadcast_to(r76_value, [$(rows)])
      tl.store($(candidate_vto_copy_32_ptr) + r76_z, r76_value)
    }
  | .scale => triton {
      r78_z = tl.arange($(rows))
      r78_value = (tl.load($(candidate_vbmm_6_ptr) + ((((r78_z / $(256)) % $(8)) * $(256)) + (((r78_z / $(16)) % $(16)) * $(16)) + (r78_z % $(16))), dtype=tl.float32) * 0.07216878364870322)
      r78_value = r78_value.to(tl.float32)
      r78_value = tl.broadcast_to(r78_value, [$(rows)])
      tl.store($(candidate_vmul_24_ptr) + r78_z, r78_value)
    }
  | .positions => triton {
      r79_z = tl.arange($(rows))
      r79_value = (tl.cast(r79_z, tl.int64) + tl.full([], $(16), dtype=tl.int64))
      r79_value = tl.broadcast_to(r79_value, [$(rows)])
      tl.store($(candidate_vadd_8_ptr) + r79_z, r79_value)
    }
  | .relative => triton {
      r80_z = tl.arange($(rows))
      r80_value = (tl.load($(candidate_vadd_8_ptr) + r80_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
      r80_value = tl.broadcast_to(r80_value, [$(rows)])
      tl.store($(candidate_vsub_5_ptr) + r80_z, r80_value)
    }
  | .causal => triton {
      r81_z = tl.arange($(rows))
      r81_value = (tl.cast((r81_z % $(16)), tl.int64) > tl.load($(candidate_vsub_5_ptr) + ((r81_z / $(16)) % $(16)), dtype=tl.int64))
      r81_value = tl.broadcast_to(r81_value, [$(rows)])
      tl.store($(candidate_vgt_1_ptr) + r81_z, r81_value)
    }
  | .mask => triton {
      r82_z = tl.arange($(rows))
      r82_value = tl.where(tl.load($(candidate_vgt_1_ptr) + ((((r82_z / $(16)) % $(16)) * $(16)) + (r82_z % $(16))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_24_ptr) + ((((r82_z / $(256)) % $(8)) * $(256)) + (((r82_z / $(16)) % $(16)) * $(16)) + (r82_z % $(16))), dtype=tl.float32))
      r82_value = r82_value.to(tl.float32)
      r82_value = tl.broadcast_to(r82_value, [$(rows)])
      tl.store($(candidate_vmasked_fill_1_ptr) + r82_z, r82_value)
    }
  | .softmax => triton {
      r83_z = tl.arange($(rows))
      r83_lane = tl.arange($(16))
      r83_row_values = tl.load($(candidate_vmasked_fill_1_ptr) + ((((r83_z[:, None] / $(256)) % $(8)) * $(256)) + (((r83_z[:, None] / $(16)) % $(16)) * $(16)) + (r83_lane[None, :] % $(16))), dtype=tl.float32)
      r83_maximum = tl.max(r83_row_values, axis=1, keep_dims=true)
      r83_weights = tl.exp(r83_row_values - r83_maximum)
      r83_total = tl.sum(r83_weights, axis=1)
      r83_maximum = tl.max(r83_row_values, axis=1)
      r83_value = tl.exp(tl.load($(candidate_vmasked_fill_1_ptr) + ((((r83_z / $(256)) % $(8)) * $(256)) + (((r83_z / $(16)) % $(16)) * $(16)) + (r83_z % $(16))), dtype=tl.float32) - r83_maximum) / r83_total
      r83_value = r83_value.to(tl.float32)
      r83_value = tl.broadcast_to(r83_value, [$(rows)])
      tl.store($(candidate_vsoftmax_1_ptr) + r83_z, r83_value)
    }
  | .narrow => triton {
      r84_z = tl.arange($(rows))
      r84_value = tl.load($(candidate_vsoftmax_1_ptr) + ((((r84_z / $(256)) % $(8)) * $(256)) + (((r84_z / $(16)) % $(16)) * $(16)) + (r84_z % $(16))), dtype=tl.float32)
      r84_value = r84_value.to(tl.bfloat16)
      r84_value = tl.broadcast_to(r84_value, [$(rows)])
      tl.store($(candidate_vto_copy_33_ptr) + r84_z, r84_value)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateSegment2Points

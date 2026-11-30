import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientDots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientStages

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (sum_fp32 sum_real)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open CandidateGradientDots (Half)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | widen | pad | differentiate | sum | narrow

structure Layout where
  offset : Nat
  count : Nat
  rows : Nat
  left : RegionName
  leftSize : Nat
  right : RegionName
  rightSize : Nat
  output : RegionName

def layout : Half → Stage → Layout
  | .later, .widen => ⟨410, 5, 131072, "candidate_vbmm_6", 131072, "", 0, "candidate_vto_copy_31"⟩
  | .later, .pad => ⟨415, 5, 132096, "candidate_vto_copy_31", 131072, "", 0, "candidate_vslice_backward"⟩
  | .later, .differentiate => ⟨420, 10, 132096, "candidate_vslice_backward", 132096, "candidate_vsoftmax_1", 132096, "candidate_vsoftmax_backward_data"⟩
  | .later, .sum => ⟨430, 6, 8, "candidate_vsoftmax_backward_data", 132096, "", 0, "candidate_vsum_1"⟩
  | .later, .narrow => ⟨436, 5, 8, "candidate_vsum_1", 8, "", 0, "candidate_vto_copy_32"⟩
  | .earlier, .widen => ⟨445, 5, 131072, "candidate_vbmm_7", 131072, "", 0, "candidate_vto_copy_33"⟩
  | .earlier, .pad => ⟨450, 5, 132096, "candidate_vto_copy_33", 131072, "", 0, "candidate_vslice_backward_1"⟩
  | .earlier, .differentiate => ⟨455, 10, 132096, "candidate_vslice_backward_1", 132096, "candidate_vsoftmax", 132096, "candidate_vsoftmax_backward_data_1"⟩
  | .earlier, .sum => ⟨465, 6, 8, "candidate_vsoftmax_backward_data_1", 132096, "", 0, "candidate_vsum_2"⟩
  | .earlier, .narrow => ⟨471, 5, 8, "candidate_vsum_2", 8, "", 0, "candidate_vto_copy_34"⟩

def code (rows : Nat) (half : Half) (stage : Stage) : ComputeKernel :=
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vbmm_7_ptr : RegionName := "candidate_vbmm_7"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  let candidate_vsoftmax_backward_data_1_ptr : RegionName := "candidate_vsoftmax_backward_data_1"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  let candidate_vto_copy_33_ptr : RegionName := "candidate_vto_copy_33"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  match half, stage with
  | .later, .widen => triton {
      r79_z = tl.arange($(rows))
      r79_value = tl.load($(candidate_vbmm_6_ptr) + ((((r79_z / $(16384)) % $(8)) * $(16384)) + (((r79_z / $(128)) % $(128)) * $(128)) + (r79_z % $(128))), dtype=tl.bfloat16)
      r79_value = r79_value.to(tl.float32)
      r79_value = tl.broadcast_to(r79_value, [$(rows)])
      tl.store($(candidate_vto_copy_31_ptr) + r79_z, r79_value)
    }
  | .later, .pad => triton {
      r80_z = tl.arange($(rows))
      r80_value = tl.where((((r80_z % $(129)) >= $(0)) & ((r80_z % $(129)) < $(128)) & (((r80_z % $(129)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_31_ptr) + ((((r80_z / $(16512)) % $(8)) * $(16384)) + (((r80_z / $(129)) % $(128)) * $(128)) + (((r80_z % $(129)) - $(0)) % $(128))), dtype=tl.float32), 0.0)
      r80_value = r80_value.to(tl.float32)
      r80_value = tl.broadcast_to(r80_value, [$(rows)])
      tl.store($(candidate_vslice_backward_ptr) + r80_z, r80_value)
    }
  | .later, .differentiate => triton {
      r81_z = tl.arange($(rows))
      r81_lane = tl.arange($(129))
      r81_row_values = tl.load($(candidate_vsoftmax_1_ptr) + ((((r81_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r81_z[:, None] / $(129)) % $(128)) * $(129)) + (r81_lane[None, :] % $(129))), dtype=tl.float32)
      r81_row_grad = tl.load($(candidate_vslice_backward_ptr) + ((((r81_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r81_z[:, None] / $(129)) % $(128)) * $(129)) + (r81_lane[None, :] % $(129))), dtype=tl.float32)
      r81_weighted = r81_row_grad * r81_row_values
      r81_dot_grad = tl.sum(r81_weighted, axis=1)
      r81_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r81_z / $(16512)) % $(8)) * $(16512)) + (((r81_z / $(129)) % $(128)) * $(129)) + (r81_z % $(129))), dtype=tl.float32) - r81_dot_grad) * tl.load($(candidate_vsoftmax_1_ptr) + ((((r81_z / $(16512)) % $(8)) * $(16512)) + (((r81_z / $(129)) % $(128)) * $(129)) + (r81_z % $(129))), dtype=tl.float32)
      r81_value = r81_value.to(tl.float32)
      r81_value = tl.broadcast_to(r81_value, [$(rows)])
      tl.store($(candidate_vsoftmax_backward_data_ptr) + r81_z, r81_value)
    }
  | .later, .sum => triton {
      r82_z = tl.arange($(rows))
      r82_lane = tl.arange($(128))
      r82_value = tl.sum(tl.load($(candidate_vsoftmax_backward_data_ptr) + ((r82_z[:, None] * $(16512)) + (r82_lane[None, :] * $(129)) + $(128)), dtype=tl.float32), axis=1)
      r82_value = r82_value.to(tl.float32)
      r82_value = tl.broadcast_to(r82_value, [$(rows)])
      tl.store($(candidate_vsum_1_ptr) + r82_z, r82_value)
    }
  | .later, .narrow => triton {
      r83_z = tl.arange($(rows))
      r83_value = tl.load($(candidate_vsum_1_ptr) + r83_z, dtype=tl.float32)
      r83_value = r83_value.to(tl.bfloat16)
      r83_value = tl.broadcast_to(r83_value, [$(rows)])
      tl.store($(candidate_vto_copy_32_ptr) + r83_z, r83_value)
    }
  | .earlier, .widen => triton {
      r85_z = tl.arange($(rows))
      r85_value = tl.load($(candidate_vbmm_7_ptr) + ((((r85_z / $(16384)) % $(8)) * $(16384)) + (((r85_z / $(128)) % $(128)) * $(128)) + (r85_z % $(128))), dtype=tl.bfloat16)
      r85_value = r85_value.to(tl.float32)
      r85_value = tl.broadcast_to(r85_value, [$(rows)])
      tl.store($(candidate_vto_copy_33_ptr) + r85_z, r85_value)
    }
  | .earlier, .pad => triton {
      r86_z = tl.arange($(rows))
      r86_value = tl.where((((r86_z % $(129)) >= $(0)) & ((r86_z % $(129)) < $(128)) & (((r86_z % $(129)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_33_ptr) + ((((r86_z / $(16512)) % $(8)) * $(16384)) + (((r86_z / $(129)) % $(128)) * $(128)) + (((r86_z % $(129)) - $(0)) % $(128))), dtype=tl.float32), 0.0)
      r86_value = r86_value.to(tl.float32)
      r86_value = tl.broadcast_to(r86_value, [$(rows)])
      tl.store($(candidate_vslice_backward_1_ptr) + r86_z, r86_value)
    }
  | .earlier, .differentiate => triton {
      r87_z = tl.arange($(rows))
      r87_lane = tl.arange($(129))
      r87_row_values = tl.load($(candidate_vsoftmax_ptr) + ((((r87_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r87_z[:, None] / $(129)) % $(128)) * $(129)) + (r87_lane[None, :] % $(129))), dtype=tl.float32)
      r87_row_grad = tl.load($(candidate_vslice_backward_1_ptr) + ((((r87_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r87_z[:, None] / $(129)) % $(128)) * $(129)) + (r87_lane[None, :] % $(129))), dtype=tl.float32)
      r87_weighted = r87_row_grad * r87_row_values
      r87_dot_grad = tl.sum(r87_weighted, axis=1)
      r87_value = (tl.load($(candidate_vslice_backward_1_ptr) + ((((r87_z / $(16512)) % $(8)) * $(16512)) + (((r87_z / $(129)) % $(128)) * $(129)) + (r87_z % $(129))), dtype=tl.float32) - r87_dot_grad) * tl.load($(candidate_vsoftmax_ptr) + ((((r87_z / $(16512)) % $(8)) * $(16512)) + (((r87_z / $(129)) % $(128)) * $(129)) + (r87_z % $(129))), dtype=tl.float32)
      r87_value = r87_value.to(tl.float32)
      r87_value = tl.broadcast_to(r87_value, [$(rows)])
      tl.store($(candidate_vsoftmax_backward_data_1_ptr) + r87_z, r87_value)
    }
  | .earlier, .sum => triton {
      r88_z = tl.arange($(rows))
      r88_lane = tl.arange($(128))
      r88_value = tl.sum(tl.load($(candidate_vsoftmax_backward_data_1_ptr) + ((r88_z[:, None] * $(16512)) + (r88_lane[None, :] * $(129)) + $(128)), dtype=tl.float32), axis=1)
      r88_value = r88_value.to(tl.float32)
      r88_value = tl.broadcast_to(r88_value, [$(rows)])
      tl.store($(candidate_vsum_2_ptr) + r88_z, r88_value)
    }
  | .earlier, .narrow => triton {
      r89_z = tl.arange($(rows))
      r89_value = tl.load($(candidate_vsum_2_ptr) + r89_z, dtype=tl.float32)
      r89_value = r89_value.to(tl.bfloat16)
      r89_value = tl.broadcast_to(r89_value, [$(rows)])
      tl.store($(candidate_vto_copy_34_ptr) + r89_z, r89_value)
    }

abbrev registered (half : Half) (stage : Stage) : List ComputeStmt :=
  (Kernels.candidate.surfaceBody.drop (layout half stage).offset).take (layout half stage).count

theorem source (half : Half) (stage : Stage) :
    (code (layout half stage).rows half stage).surfaceBody = registered half stage := by
  cases half <;> cases stage <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (half : Half) (stage : Stage) (s : State Word) :
    {t : State Word // run (model rest) (code rows half stage).surfaceBody s = some t} := by
  cases half <;> cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
       sum_fp32, sum_real]
     try rfl)

theorem safe (rest : Algebra Word) (rows : Nat) (half : Half) (stage : Stage) (s : State Word) (limits : RegionName → Nat)
    (fits : rows ≤ (layout half stage).rows)
    (left : (layout half stage).leftSize ≤ limits (layout half stage).left)
    (right : (layout half stage).rightSize ≤ limits (layout half stage).right)
    (write : rows ≤ limits (layout half stage).output) :
    Safety.traceSafeList (model rest) limits (code rows half stage).surfaceBody s := by
  cases half <;> cases stage <;> simp only [layout] at fits left right write
  all_goals
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      sum_fp32, sum_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (half : Half) (stage : Stage) (s : State Word) :
    Trace (model rest) WitnessInput.bounds
       (registered half stage) s
      (evaluate rest (layout half stage).rows half stage s).val := by
  rw [← source half stage]
  exact ⟨(evaluate ..).property,
    safe rest (layout half stage).rows half stage s WitnessInput.bounds (Nat.le_refl _)
      (by cases half <;> cases stage <;> decide +kernel) (by cases half <;> cases stage <;> decide +kernel)
      (by cases half <;> cases stage <;> decide +kernel)⟩


#axiomsClean source
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientStages

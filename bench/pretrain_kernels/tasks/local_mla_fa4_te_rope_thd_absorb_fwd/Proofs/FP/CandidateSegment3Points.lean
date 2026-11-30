import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment3Points

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model sum_fp32 sum_real max_fp32 max_real)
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
  | packQueryRotary
  | packKeyRotary
  | packQueryLatent
  | packKeyLatent
  | add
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
  | .packQueryRotary => ⟨481, 5, 32768, "candidate_vadd_5", 65536, "", 0, "candidate_vto_copy_38"⟩
  | .packKeyRotary => ⟨486, 5, 4096, "candidate_vadd_6", 8192, "", 0, "candidate_vto_copy_39"⟩
  | .packQueryLatent => ⟨495, 5, 262144, "candidate_vbmm_2", 524288, "", 0, "candidate_vto_copy_40"⟩
  | .packKeyLatent => ⟨500, 5, 32768, "candidate_vto_copy_23", 65536, "", 0, "candidate_vto_copy_41"⟩
  | .add => ⟨513, 5, 32768, "candidate_vbmm_5", 32768, "candidate_vmm_7", 32768, "candidate_vadd_11"⟩
  | .scale => ⟨518, 5, 32768, "candidate_vadd_11", 32768, "", 0, "candidate_vmul_25"⟩
  | .positions => ⟨523, 4, 64, "", 0, "", 0, "candidate_vadd_12"⟩
  | .relative => ⟨527, 4, 64, "candidate_vadd_12", 64, "", 0, "candidate_vsub_6"⟩
  | .causal => ⟨531, 4, 4096, "candidate_vsub_6", 64, "", 0, "candidate_vgt_2"⟩
  | .mask => ⟨535, 5, 32768, "candidate_vgt_2", 4096, "candidate_vmul_25", 32768, "candidate_vmasked_fill_2"⟩
  | .softmax => ⟨540, 11, 32768, "candidate_vmasked_fill_2", 32768, "", 0, "candidate_vsoftmax_2"⟩
  | .narrow => ⟨551, 5, 32768, "candidate_vsoftmax_2", 32768, "", 0, "candidate_vto_copy_42"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_11_ptr : RegionName := "candidate_vadd_11"
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  let candidate_vgt_2_ptr : RegionName := "candidate_vgt_2"
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  let candidate_vmm_7_ptr : RegionName := "candidate_vmm_7"
  let candidate_vmul_25_ptr : RegionName := "candidate_vmul_25"
  let candidate_vsoftmax_2_ptr : RegionName := "candidate_vsoftmax_2"
  let candidate_vsub_6_ptr : RegionName := "candidate_vsub_6"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vto_copy_38_ptr : RegionName := "candidate_vto_copy_38"
  let candidate_vto_copy_39_ptr : RegionName := "candidate_vto_copy_39"
  let candidate_vto_copy_40_ptr : RegionName := "candidate_vto_copy_40"
  let candidate_vto_copy_41_ptr : RegionName := "candidate_vto_copy_41"
  let candidate_vto_copy_42_ptr : RegionName := "candidate_vto_copy_42"
  match stage with
  | .packQueryRotary => triton {
      r91_z = tl.arange($(rows))
      r91_value = tl.load($(candidate_vadd_5_ptr) + ((((r91_z / $(64)) % $(64)) * $(512)) + (((r91_z / $(4096)) % $(8)) * $(64)) + (r91_z % $(64)) + $(32768)), dtype=tl.bfloat16)
      r91_value = r91_value.to(tl.float32)
      r91_value = tl.broadcast_to(r91_value, [$(rows)])
      tl.store($(candidate_vto_copy_38_ptr) + r91_z, r91_value)
    }
  | .packKeyRotary => triton {
      r92_z = tl.arange($(rows))
      r92_value = tl.load($(candidate_vadd_6_ptr) + ((((r92_z / $(64)) % $(64)) * $(64)) + (r92_z % $(64)) + $(4096)), dtype=tl.bfloat16)
      r92_value = r92_value.to(tl.float32)
      r92_value = tl.broadcast_to(r92_value, [$(rows)])
      tl.store($(candidate_vto_copy_39_ptr) + r92_z, r92_value)
    }
  | .packQueryLatent => triton {
      r94_z = tl.arange($(rows))
      r94_value = tl.load($(candidate_vbmm_2_ptr) + ((((r94_z / $(32768)) % $(8)) * $(65536)) + (((r94_z / $(512)) % $(64)) * $(512)) + (r94_z % $(512)) + $(32768)), dtype=tl.bfloat16)
      r94_value = r94_value.to(tl.float32)
      r94_value = tl.broadcast_to(r94_value, [$(rows)])
      tl.store($(candidate_vto_copy_40_ptr) + r94_z, r94_value)
    }
  | .packKeyLatent => triton {
      r95_z = tl.arange($(rows))
      r95_value = tl.load($(candidate_vto_copy_23_ptr) + ((((r95_z / $(512)) % $(64)) * $(512)) + (r95_z % $(512)) + $(32768)), dtype=tl.bfloat16)
      r95_value = r95_value.to(tl.float32)
      r95_value = tl.broadcast_to(r95_value, [$(rows)])
      tl.store($(candidate_vto_copy_41_ptr) + r95_z, r95_value)
    }
  | .add => triton {
      r97_z = tl.arange($(rows))
      r97_value = (tl.load($(candidate_vbmm_5_ptr) + ((((r97_z / $(4096)) % $(8)) * $(4096)) + (((r97_z / $(64)) % $(64)) * $(64)) + (r97_z % $(64))), dtype=tl.float32) + tl.load($(candidate_vmm_7_ptr) + ((((r97_z / $(4096)) % $(8)) * $(4096)) + (((r97_z / $(64)) % $(64)) * $(64)) + (r97_z % $(64))), dtype=tl.float32))
      r97_value = r97_value.to(tl.float32)
      r97_value = tl.broadcast_to(r97_value, [$(rows)])
      tl.store($(candidate_vadd_11_ptr) + r97_z, r97_value)
    }
  | .scale => triton {
      r98_z = tl.arange($(rows))
      r98_value = (tl.load($(candidate_vadd_11_ptr) + ((((r98_z / $(4096)) % $(8)) * $(4096)) + (((r98_z / $(64)) % $(64)) * $(64)) + (r98_z % $(64))), dtype=tl.float32) * 0.07216878364870322)
      r98_value = r98_value.to(tl.float32)
      r98_value = tl.broadcast_to(r98_value, [$(rows)])
      tl.store($(candidate_vmul_25_ptr) + r98_z, r98_value)
    }
  | .positions => triton {
      r99_z = tl.arange($(rows))
      r99_value = (tl.cast(r99_z, tl.int64) + tl.full([], $(64), dtype=tl.int64))
      r99_value = tl.broadcast_to(r99_value, [$(rows)])
      tl.store($(candidate_vadd_12_ptr) + r99_z, r99_value)
    }
  | .relative => triton {
      r100_z = tl.arange($(rows))
      r100_value = (tl.load($(candidate_vadd_12_ptr) + r100_z, dtype=tl.int64) - tl.full([], $(64), dtype=tl.int64))
      r100_value = tl.broadcast_to(r100_value, [$(rows)])
      tl.store($(candidate_vsub_6_ptr) + r100_z, r100_value)
    }
  | .causal => triton {
      r101_z = tl.arange($(rows))
      r101_value = (tl.cast((r101_z % $(64)), tl.int64) > tl.load($(candidate_vsub_6_ptr) + ((r101_z / $(64)) % $(64)), dtype=tl.int64))
      r101_value = tl.broadcast_to(r101_value, [$(rows)])
      tl.store($(candidate_vgt_2_ptr) + r101_z, r101_value)
    }
  | .mask => triton {
      r102_z = tl.arange($(rows))
      r102_value = tl.where(tl.load($(candidate_vgt_2_ptr) + ((((r102_z / $(64)) % $(64)) * $(64)) + (r102_z % $(64))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_25_ptr) + ((((r102_z / $(4096)) % $(8)) * $(4096)) + (((r102_z / $(64)) % $(64)) * $(64)) + (r102_z % $(64))), dtype=tl.float32))
      r102_value = r102_value.to(tl.float32)
      r102_value = tl.broadcast_to(r102_value, [$(rows)])
      tl.store($(candidate_vmasked_fill_2_ptr) + r102_z, r102_value)
    }
  | .softmax => triton {
      r103_z = tl.arange($(rows))
      r103_lane = tl.arange($(64))
      r103_row_values = tl.load($(candidate_vmasked_fill_2_ptr) + ((((r103_z[:, None] / $(4096)) % $(8)) * $(4096)) + (((r103_z[:, None] / $(64)) % $(64)) * $(64)) + (r103_lane[None, :] % $(64))), dtype=tl.float32)
      r103_maximum = tl.max(r103_row_values, axis=1, keep_dims=true)
      r103_weights = tl.exp(r103_row_values - r103_maximum)
      r103_total = tl.sum(r103_weights, axis=1)
      r103_maximum = tl.max(r103_row_values, axis=1)
      r103_value = tl.exp(tl.load($(candidate_vmasked_fill_2_ptr) + ((((r103_z / $(4096)) % $(8)) * $(4096)) + (((r103_z / $(64)) % $(64)) * $(64)) + (r103_z % $(64))), dtype=tl.float32) - r103_maximum) / r103_total
      r103_value = r103_value.to(tl.float32)
      r103_value = tl.broadcast_to(r103_value, [$(rows)])
      tl.store($(candidate_vsoftmax_2_ptr) + r103_z, r103_value)
    }
  | .narrow => triton {
      r104_z = tl.arange($(rows))
      r104_value = tl.load($(candidate_vsoftmax_2_ptr) + ((((r104_z / $(4096)) % $(8)) * $(4096)) + (((r104_z / $(64)) % $(64)) * $(64)) + (r104_z % $(64))), dtype=tl.float32)
      r104_value = r104_value.to(tl.bfloat16)
      r104_value = tl.broadcast_to(r104_value, [$(rows)])
      tl.store($(candidate_vto_copy_42_ptr) + r104_z, r104_value)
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
  exact ⟨evaluated.val, TraceSources.pin ran (source shifted stage)⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment3Points

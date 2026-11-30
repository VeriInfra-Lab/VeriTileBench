import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment2Points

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
  | .packQueryRotary => ⟨398, 5, 8192, "candidate_vadd_5", 65536, "", 0, "candidate_vto_copy_33"⟩
  | .packKeyRotary => ⟨403, 5, 1024, "candidate_vadd_6", 8192, "", 0, "candidate_vto_copy_34"⟩
  | .packQueryLatent => ⟨412, 5, 65536, "candidate_vbmm_2", 524288, "", 0, "candidate_vto_copy_35"⟩
  | .packKeyLatent => ⟨417, 5, 8192, "candidate_vto_copy_23", 65536, "", 0, "candidate_vto_copy_36"⟩
  | .add => ⟨430, 5, 2048, "candidate_vbmm_4", 2048, "candidate_vmm_5", 2048, "candidate_vadd_9"⟩
  | .scale => ⟨435, 5, 2048, "candidate_vadd_9", 2048, "", 0, "candidate_vmul_24"⟩
  | .positions => ⟨440, 4, 16, "", 0, "", 0, "candidate_vadd_10"⟩
  | .relative => ⟨444, 4, 16, "candidate_vadd_10", 16, "", 0, "candidate_vsub_5"⟩
  | .causal => ⟨448, 4, 256, "candidate_vsub_5", 16, "", 0, "candidate_vgt_1"⟩
  | .mask => ⟨452, 5, 2048, "candidate_vgt_1", 256, "candidate_vmul_24", 2048, "candidate_vmasked_fill_1"⟩
  | .softmax => ⟨457, 11, 2048, "candidate_vmasked_fill_1", 2048, "", 0, "candidate_vsoftmax_1"⟩
  | .narrow => ⟨468, 5, 2048, "candidate_vsoftmax_1", 2048, "", 0, "candidate_vto_copy_37"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vadd_9_ptr : RegionName := "candidate_vadd_9"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  let candidate_vgt_1_ptr : RegionName := "candidate_vgt_1"
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  let candidate_vsub_5_ptr : RegionName := "candidate_vsub_5"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vto_copy_33_ptr : RegionName := "candidate_vto_copy_33"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  let candidate_vto_copy_36_ptr : RegionName := "candidate_vto_copy_36"
  let candidate_vto_copy_37_ptr : RegionName := "candidate_vto_copy_37"
  match stage with
  | .packQueryRotary => triton {
      r76_z = tl.arange($(rows))
      r76_value = tl.load($(candidate_vadd_5_ptr) + ((((r76_z / $(64)) % $(16)) * $(512)) + (((r76_z / $(1024)) % $(8)) * $(64)) + (r76_z % $(64)) + $(24576)), dtype=tl.bfloat16)
      r76_value = r76_value.to(tl.float32)
      r76_value = tl.broadcast_to(r76_value, [$(rows)])
      tl.store($(candidate_vto_copy_33_ptr) + r76_z, r76_value)
    }
  | .packKeyRotary => triton {
      r77_z = tl.arange($(rows))
      r77_value = tl.load($(candidate_vadd_6_ptr) + ((((r77_z / $(64)) % $(16)) * $(64)) + (r77_z % $(64)) + $(3072)), dtype=tl.bfloat16)
      r77_value = r77_value.to(tl.float32)
      r77_value = tl.broadcast_to(r77_value, [$(rows)])
      tl.store($(candidate_vto_copy_34_ptr) + r77_z, r77_value)
    }
  | .packQueryLatent => triton {
      r79_z = tl.arange($(rows))
      r79_value = tl.load($(candidate_vbmm_2_ptr) + ((((r79_z / $(8192)) % $(8)) * $(65536)) + (((r79_z / $(512)) % $(16)) * $(512)) + (r79_z % $(512)) + $(24576)), dtype=tl.bfloat16)
      r79_value = r79_value.to(tl.float32)
      r79_value = tl.broadcast_to(r79_value, [$(rows)])
      tl.store($(candidate_vto_copy_35_ptr) + r79_z, r79_value)
    }
  | .packKeyLatent => triton {
      r80_z = tl.arange($(rows))
      r80_value = tl.load($(candidate_vto_copy_23_ptr) + ((((r80_z / $(512)) % $(16)) * $(512)) + (r80_z % $(512)) + $(24576)), dtype=tl.bfloat16)
      r80_value = r80_value.to(tl.float32)
      r80_value = tl.broadcast_to(r80_value, [$(rows)])
      tl.store($(candidate_vto_copy_36_ptr) + r80_z, r80_value)
    }
  | .add => triton {
      r82_z = tl.arange($(rows))
      r82_value = (tl.load($(candidate_vbmm_4_ptr) + ((((r82_z / $(256)) % $(8)) * $(256)) + (((r82_z / $(16)) % $(16)) * $(16)) + (r82_z % $(16))), dtype=tl.float32) + tl.load($(candidate_vmm_5_ptr) + ((((r82_z / $(256)) % $(8)) * $(256)) + (((r82_z / $(16)) % $(16)) * $(16)) + (r82_z % $(16))), dtype=tl.float32))
      r82_value = r82_value.to(tl.float32)
      r82_value = tl.broadcast_to(r82_value, [$(rows)])
      tl.store($(candidate_vadd_9_ptr) + r82_z, r82_value)
    }
  | .scale => triton {
      r83_z = tl.arange($(rows))
      r83_value = (tl.load($(candidate_vadd_9_ptr) + ((((r83_z / $(256)) % $(8)) * $(256)) + (((r83_z / $(16)) % $(16)) * $(16)) + (r83_z % $(16))), dtype=tl.float32) * 0.07216878364870322)
      r83_value = r83_value.to(tl.float32)
      r83_value = tl.broadcast_to(r83_value, [$(rows)])
      tl.store($(candidate_vmul_24_ptr) + r83_z, r83_value)
    }
  | .positions => triton {
      r84_z = tl.arange($(rows))
      r84_value = (tl.cast(r84_z, tl.int64) + tl.full([], $(16), dtype=tl.int64))
      r84_value = tl.broadcast_to(r84_value, [$(rows)])
      tl.store($(candidate_vadd_10_ptr) + r84_z, r84_value)
    }
  | .relative => triton {
      r85_z = tl.arange($(rows))
      r85_value = (tl.load($(candidate_vadd_10_ptr) + r85_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
      r85_value = tl.broadcast_to(r85_value, [$(rows)])
      tl.store($(candidate_vsub_5_ptr) + r85_z, r85_value)
    }
  | .causal => triton {
      r86_z = tl.arange($(rows))
      r86_value = (tl.cast((r86_z % $(16)), tl.int64) > tl.load($(candidate_vsub_5_ptr) + ((r86_z / $(16)) % $(16)), dtype=tl.int64))
      r86_value = tl.broadcast_to(r86_value, [$(rows)])
      tl.store($(candidate_vgt_1_ptr) + r86_z, r86_value)
    }
  | .mask => triton {
      r87_z = tl.arange($(rows))
      r87_value = tl.where(tl.load($(candidate_vgt_1_ptr) + ((((r87_z / $(16)) % $(16)) * $(16)) + (r87_z % $(16))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_24_ptr) + ((((r87_z / $(256)) % $(8)) * $(256)) + (((r87_z / $(16)) % $(16)) * $(16)) + (r87_z % $(16))), dtype=tl.float32))
      r87_value = r87_value.to(tl.float32)
      r87_value = tl.broadcast_to(r87_value, [$(rows)])
      tl.store($(candidate_vmasked_fill_1_ptr) + r87_z, r87_value)
    }
  | .softmax => triton {
      r88_z = tl.arange($(rows))
      r88_lane = tl.arange($(16))
      r88_row_values = tl.load($(candidate_vmasked_fill_1_ptr) + ((((r88_z[:, None] / $(256)) % $(8)) * $(256)) + (((r88_z[:, None] / $(16)) % $(16)) * $(16)) + (r88_lane[None, :] % $(16))), dtype=tl.float32)
      r88_maximum = tl.max(r88_row_values, axis=1, keep_dims=true)
      r88_weights = tl.exp(r88_row_values - r88_maximum)
      r88_total = tl.sum(r88_weights, axis=1)
      r88_maximum = tl.max(r88_row_values, axis=1)
      r88_value = tl.exp(tl.load($(candidate_vmasked_fill_1_ptr) + ((((r88_z / $(256)) % $(8)) * $(256)) + (((r88_z / $(16)) % $(16)) * $(16)) + (r88_z % $(16))), dtype=tl.float32) - r88_maximum) / r88_total
      r88_value = r88_value.to(tl.float32)
      r88_value = tl.broadcast_to(r88_value, [$(rows)])
      tl.store($(candidate_vsoftmax_1_ptr) + r88_z, r88_value)
    }
  | .narrow => triton {
      r89_z = tl.arange($(rows))
      r89_value = tl.load($(candidate_vsoftmax_1_ptr) + ((((r89_z / $(256)) % $(8)) * $(256)) + (((r89_z / $(16)) % $(16)) * $(16)) + (r89_z % $(16))), dtype=tl.float32)
      r89_value = r89_value.to(tl.bfloat16)
      r89_value = tl.broadcast_to(r89_value, [$(rows)])
      tl.store($(candidate_vto_copy_37_ptr) + r89_z, r89_value)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateSegment2Points

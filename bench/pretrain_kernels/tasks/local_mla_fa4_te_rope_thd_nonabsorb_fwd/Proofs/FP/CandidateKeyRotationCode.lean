import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotationCode

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | odd
  | exchange
  | direct
  | cross
  | sum

structure Layout where
  offset : Nat
  rows : Nat
  left : RegionName
  leftSize : Nat
  right : RegionName
  rightSize : Nat
  output : RegionName

def layout : Stage → Layout
  | .odd => ⟨286, 4096, "candidate_vmm_2", 40960, "candidate_vmm_2", 40960, "candidate_vneg_1"⟩
  | .exchange => ⟨291, 8192, "candidate_vneg_1", 4096, "candidate_vmm_2", 40960, "candidate_vstack_1"⟩
  | .direct => ⟨296, 8192, "candidate_vmm_2", 40960, "candidate_vto_copy_26", 8192, "candidate_vmul_21"⟩
  | .cross => ⟨301, 8192, "candidate_vstack_1", 8192, "candidate_vto_copy_27", 8192, "candidate_vmul_22"⟩
  | .sum => ⟨306, 8192, "candidate_vmul_21", 8192, "candidate_vmul_22", 8192, "candidate_vadd_6"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmul_21_ptr : RegionName := "candidate_vmul_21"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  let candidate_vstack_1_ptr : RegionName := "candidate_vstack_1"
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  match stage with
  | .odd => triton {
      r55_z = tl.arange($(rows))
      r55_value = -tl.load($(candidate_vmm_2_ptr) + ((((r55_z / $(32)) % $(128)) * $(320)) + ((r55_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16)
      r55_value = r55_value.to(tl.bfloat16)
      r55_value = tl.broadcast_to(r55_value, [$(rows)])
      tl.store($(candidate_vneg_1_ptr) + r55_z, r55_value)
    }
  | .exchange => triton {
      r56_z = tl.arange($(rows))
      r56_value = tl.where((r56_z % $(2)) < $(1), tl.load($(candidate_vneg_1_ptr) + ((((r56_z / $(64)) % $(128)) * $(32)) + ((r56_z / $(2)) % $(32))), dtype=tl.bfloat16), tl.load($(candidate_vmm_2_ptr) + ((((r56_z / $(64)) % $(128)) * $(320)) + (((r56_z / $(2)) % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16))
      r56_value = r56_value.to(tl.bfloat16)
      r56_value = tl.broadcast_to(r56_value, [$(rows)])
      tl.store($(candidate_vstack_1_ptr) + r56_z, r56_value)
    }
  | .direct => triton {
      r57_z = tl.arange($(rows))
      r57_value = (tl.load($(candidate_vmm_2_ptr) + ((((r57_z / $(64)) % $(128)) * $(320)) + (r57_z % $(64)) + $(256)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_26_ptr) + ((((r57_z / $(64)) % $(128)) * $(64)) + (r57_z % $(64))), dtype=tl.bfloat16))
      r57_value = r57_value.to(tl.bfloat16)
      r57_value = tl.broadcast_to(r57_value, [$(rows)])
      tl.store($(candidate_vmul_21_ptr) + r57_z, r57_value)
    }
  | .cross => triton {
      r58_z = tl.arange($(rows))
      r58_value = (tl.load($(candidate_vstack_1_ptr) + ((((r58_z / $(64)) % $(128)) * $(64)) + (((((((r58_z / $(64)) % $(128)) * $(64)) + (r58_z % $(64))) / $(2)) % $(32)) * $(2)) + (((((r58_z / $(64)) % $(128)) * $(64)) + (r58_z % $(64))) % $(2))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_27_ptr) + ((((r58_z / $(64)) % $(128)) * $(64)) + (r58_z % $(64))), dtype=tl.bfloat16))
      r58_value = r58_value.to(tl.bfloat16)
      r58_value = tl.broadcast_to(r58_value, [$(rows)])
      tl.store($(candidate_vmul_22_ptr) + r58_z, r58_value)
    }
  | .sum => triton {
      r59_z = tl.arange($(rows))
      r59_value = (tl.load($(candidate_vmul_21_ptr) + ((((r59_z / $(64)) % $(128)) * $(64)) + (r59_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_22_ptr) + ((((r59_z / $(64)) % $(128)) * $(64)) + (r59_z % $(64))), dtype=tl.bfloat16))
      r59_value = r59_value.to(tl.bfloat16)
      r59_value = tl.broadcast_to(r59_value, [$(rows)])
      tl.store($(candidate_vadd_6_ptr) + r59_z, r59_value)
    }

theorem source (shifted : Bool) (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((SourceLayout.candidateBody shifted).drop (layout stage).offset).take 5 := by
  cases stage <;> cases shifted <;> rfl

def evaluate (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (model M) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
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
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    have inside := i.isLt
    first
    | exact inside.trans_le write
    | exact Nat.lt_of_lt_of_le (by omega) left
    | exact Nat.lt_of_lt_of_le (by omega) right

theorem frame (M : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ (layout stage).output) :
    (evaluate M rows stage s).val.mem r i = s.mem r i := by
  cases stage <;>
    (simp only [evaluate]
     exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows _ _ _ r i (Or.inl outside))

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean frame

end

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotationCode

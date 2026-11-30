import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceKeyRotationCode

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
  | evenDirect
  | oddCross
  | even
  | oddDirect
  | evenCross
  | odd
  | pack

structure Layout where
  offset : Nat
  rows : Nat
  left : RegionName
  leftSize : Nat
  right : RegionName
  rightSize : Nat
  output : RegionName

def layout : Stage → Layout
  | .evenDirect => ⟨335, 9216, "vmm_2", 165888, "vto_copy_14", 18432, "vmul_17"⟩
  | .oddCross => ⟨340, 9216, "vmm_2", 165888, "vto_copy_15", 18432, "vmul_18"⟩
  | .even => ⟨345, 9216, "vmul_17", 9216, "vmul_18", 9216, "vsub_14"⟩
  | .oddDirect => ⟨350, 9216, "vmm_2", 165888, "vto_copy_14", 18432, "vmul_19"⟩
  | .evenCross => ⟨355, 9216, "vmm_2", 165888, "vto_copy_15", 18432, "vmul_20"⟩
  | .odd => ⟨360, 9216, "vmul_19", 9216, "vmul_20", 9216, "vadd_5"⟩
  | .pack => ⟨365, 18432, "vsub_14", 9216, "vadd_5", 9216, "vcat_6"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let vadd_5_ptr : RegionName := "vadd_5"
  let vcat_6_ptr : RegionName := "vcat_6"
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmul_17_ptr : RegionName := "vmul_17"
  let vmul_18_ptr : RegionName := "vmul_18"
  let vmul_19_ptr : RegionName := "vmul_19"
  let vmul_20_ptr : RegionName := "vmul_20"
  let vsub_14_ptr : RegionName := "vsub_14"
  let vto_copy_14_ptr : RegionName := "vto_copy_14"
  let vto_copy_15_ptr : RegionName := "vto_copy_15"
  match stage with
  | .evenDirect => triton {
      r66_z = tl.arange($(rows))
      r66_value = (tl.load($(vmm_2_ptr) + ((((r66_z / $(32)) % $(288)) * $(576)) + ((r66_z % $(32)) * $(2)) + $(512)), dtype=tl.bfloat16) * tl.load($(vto_copy_14_ptr) + ((((r66_z / $(32)) % $(288)) * $(64)) + (r66_z % $(32))), dtype=tl.bfloat16))
      r66_value = r66_value.to(tl.bfloat16)
      r66_value = tl.broadcast_to(r66_value, [$(rows)])
      tl.store($(vmul_17_ptr) + r66_z, r66_value)
    }
  | .oddCross => triton {
      r67_z = tl.arange($(rows))
      r67_value = (tl.load($(vmm_2_ptr) + ((((r67_z / $(32)) % $(288)) * $(576)) + ((r67_z % $(32)) * $(2)) + $(513)), dtype=tl.bfloat16) * tl.load($(vto_copy_15_ptr) + ((((r67_z / $(32)) % $(288)) * $(64)) + (r67_z % $(32))), dtype=tl.bfloat16))
      r67_value = r67_value.to(tl.bfloat16)
      r67_value = tl.broadcast_to(r67_value, [$(rows)])
      tl.store($(vmul_18_ptr) + r67_z, r67_value)
    }
  | .even => triton {
      r68_z = tl.arange($(rows))
      r68_value = (tl.load($(vmul_17_ptr) + ((((r68_z / $(32)) % $(288)) * $(32)) + (r68_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_18_ptr) + ((((r68_z / $(32)) % $(288)) * $(32)) + (r68_z % $(32))), dtype=tl.bfloat16))
      r68_value = r68_value.to(tl.bfloat16)
      r68_value = tl.broadcast_to(r68_value, [$(rows)])
      tl.store($(vsub_14_ptr) + r68_z, r68_value)
    }
  | .oddDirect => triton {
      r69_z = tl.arange($(rows))
      r69_value = (tl.load($(vmm_2_ptr) + ((((r69_z / $(32)) % $(288)) * $(576)) + ((r69_z % $(32)) * $(2)) + $(513)), dtype=tl.bfloat16) * tl.load($(vto_copy_14_ptr) + ((((r69_z / $(32)) % $(288)) * $(64)) + (r69_z % $(32))), dtype=tl.bfloat16))
      r69_value = r69_value.to(tl.bfloat16)
      r69_value = tl.broadcast_to(r69_value, [$(rows)])
      tl.store($(vmul_19_ptr) + r69_z, r69_value)
    }
  | .evenCross => triton {
      r70_z = tl.arange($(rows))
      r70_value = (tl.load($(vmm_2_ptr) + ((((r70_z / $(32)) % $(288)) * $(576)) + ((r70_z % $(32)) * $(2)) + $(512)), dtype=tl.bfloat16) * tl.load($(vto_copy_15_ptr) + ((((r70_z / $(32)) % $(288)) * $(64)) + (r70_z % $(32))), dtype=tl.bfloat16))
      r70_value = r70_value.to(tl.bfloat16)
      r70_value = tl.broadcast_to(r70_value, [$(rows)])
      tl.store($(vmul_20_ptr) + r70_z, r70_value)
    }
  | .odd => triton {
      r71_z = tl.arange($(rows))
      r71_value = (tl.load($(vmul_19_ptr) + ((((r71_z / $(32)) % $(288)) * $(32)) + (r71_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_20_ptr) + ((((r71_z / $(32)) % $(288)) * $(32)) + (r71_z % $(32))), dtype=tl.bfloat16))
      r71_value = r71_value.to(tl.bfloat16)
      r71_value = tl.broadcast_to(r71_value, [$(rows)])
      tl.store($(vadd_5_ptr) + r71_z, r71_value)
    }
  | .pack => triton {
      r72_z = tl.arange($(rows))
      r72_value = tl.where((r72_z % $(64)) < $(32), tl.load($(vsub_14_ptr) + ((((r72_z / $(64)) % $(288)) * $(32)) + (((r72_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_5_ptr) + ((((r72_z / $(64)) % $(288)) * $(32)) + (((r72_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
      r72_value = r72_value.to(tl.bfloat16)
      r72_value = tl.broadcast_to(r72_value, [$(rows)])
      tl.store($(vcat_6_ptr) + r72_z, r72_value)
    }

theorem source (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((Kernels.original.surfaceBody).drop (layout stage).offset).take 5 := by
  cases stage <;> rfl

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

end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceKeyRotationCode

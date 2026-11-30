import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceQueryRotationCode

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
  | .evenDirect => ⟨296, 32768, "vmm_1", 262144, "vto_copy_14", 8192, "vmul_13"⟩
  | .oddCross => ⟨301, 32768, "vmm_1", 262144, "vto_copy_15", 8192, "vmul_14"⟩
  | .even => ⟨306, 32768, "vmul_13", 32768, "vmul_14", 32768, "vsub_4"⟩
  | .oddDirect => ⟨311, 32768, "vmm_1", 262144, "vto_copy_14", 8192, "vmul_15"⟩
  | .evenCross => ⟨316, 32768, "vmm_1", 262144, "vto_copy_15", 8192, "vmul_16"⟩
  | .odd => ⟨321, 32768, "vmul_15", 32768, "vmul_16", 32768, "vadd_4"⟩
  | .pack => ⟨326, 65536, "vsub_4", 32768, "vadd_4", 32768, "vcat_4"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let vadd_4_ptr : RegionName := "vadd_4"
  let vcat_4_ptr : RegionName := "vcat_4"
  let vmm_1_ptr : RegionName := "vmm_1"
  let vmul_13_ptr : RegionName := "vmul_13"
  let vmul_14_ptr : RegionName := "vmul_14"
  let vmul_15_ptr : RegionName := "vmul_15"
  let vmul_16_ptr : RegionName := "vmul_16"
  let vsub_4_ptr : RegionName := "vsub_4"
  let vto_copy_14_ptr : RegionName := "vto_copy_14"
  let vto_copy_15_ptr : RegionName := "vto_copy_15"
  match stage with
  | .evenDirect => triton {
      r58_z = tl.arange($(rows))
      r58_value = (tl.load($(vmm_1_ptr) + ((((r58_z / $(32)) % $(128)) * $(2048)) + (((r58_z / $(4096)) % $(8)) * $(256)) + ((r58_z % $(32)) * $(2)) + $(192)), dtype=tl.bfloat16) * tl.load($(vto_copy_14_ptr) + ((((r58_z / $(32)) % $(128)) * $(64)) + (r58_z % $(32))), dtype=tl.bfloat16))
      r58_value = r58_value.to(tl.bfloat16)
      r58_value = tl.broadcast_to(r58_value, [$(rows)])
      tl.store($(vmul_13_ptr) + r58_z, r58_value)
    }
  | .oddCross => triton {
      r59_z = tl.arange($(rows))
      r59_value = (tl.load($(vmm_1_ptr) + ((((r59_z / $(32)) % $(128)) * $(2048)) + (((r59_z / $(4096)) % $(8)) * $(256)) + ((r59_z % $(32)) * $(2)) + $(193)), dtype=tl.bfloat16) * tl.load($(vto_copy_15_ptr) + ((((r59_z / $(32)) % $(128)) * $(64)) + (r59_z % $(32))), dtype=tl.bfloat16))
      r59_value = r59_value.to(tl.bfloat16)
      r59_value = tl.broadcast_to(r59_value, [$(rows)])
      tl.store($(vmul_14_ptr) + r59_z, r59_value)
    }
  | .even => triton {
      r60_z = tl.arange($(rows))
      r60_value = (tl.load($(vmul_13_ptr) + ((((r60_z / $(4096)) % $(8)) * $(4096)) + (((r60_z / $(32)) % $(128)) * $(32)) + (r60_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_14_ptr) + ((((r60_z / $(4096)) % $(8)) * $(4096)) + (((r60_z / $(32)) % $(128)) * $(32)) + (r60_z % $(32))), dtype=tl.bfloat16))
      r60_value = r60_value.to(tl.bfloat16)
      r60_value = tl.broadcast_to(r60_value, [$(rows)])
      tl.store($(vsub_4_ptr) + r60_z, r60_value)
    }
  | .oddDirect => triton {
      r61_z = tl.arange($(rows))
      r61_value = (tl.load($(vmm_1_ptr) + ((((r61_z / $(32)) % $(128)) * $(2048)) + (((r61_z / $(4096)) % $(8)) * $(256)) + ((r61_z % $(32)) * $(2)) + $(193)), dtype=tl.bfloat16) * tl.load($(vto_copy_14_ptr) + ((((r61_z / $(32)) % $(128)) * $(64)) + (r61_z % $(32))), dtype=tl.bfloat16))
      r61_value = r61_value.to(tl.bfloat16)
      r61_value = tl.broadcast_to(r61_value, [$(rows)])
      tl.store($(vmul_15_ptr) + r61_z, r61_value)
    }
  | .evenCross => triton {
      r62_z = tl.arange($(rows))
      r62_value = (tl.load($(vmm_1_ptr) + ((((r62_z / $(32)) % $(128)) * $(2048)) + (((r62_z / $(4096)) % $(8)) * $(256)) + ((r62_z % $(32)) * $(2)) + $(192)), dtype=tl.bfloat16) * tl.load($(vto_copy_15_ptr) + ((((r62_z / $(32)) % $(128)) * $(64)) + (r62_z % $(32))), dtype=tl.bfloat16))
      r62_value = r62_value.to(tl.bfloat16)
      r62_value = tl.broadcast_to(r62_value, [$(rows)])
      tl.store($(vmul_16_ptr) + r62_z, r62_value)
    }
  | .odd => triton {
      r63_z = tl.arange($(rows))
      r63_value = (tl.load($(vmul_15_ptr) + ((((r63_z / $(4096)) % $(8)) * $(4096)) + (((r63_z / $(32)) % $(128)) * $(32)) + (r63_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_16_ptr) + ((((r63_z / $(4096)) % $(8)) * $(4096)) + (((r63_z / $(32)) % $(128)) * $(32)) + (r63_z % $(32))), dtype=tl.bfloat16))
      r63_value = r63_value.to(tl.bfloat16)
      r63_value = tl.broadcast_to(r63_value, [$(rows)])
      tl.store($(vadd_4_ptr) + r63_z, r63_value)
    }
  | .pack => triton {
      r64_z = tl.arange($(rows))
      r64_value = tl.where((r64_z % $(64)) < $(32), tl.load($(vsub_4_ptr) + ((((r64_z / $(8192)) % $(8)) * $(4096)) + (((r64_z / $(64)) % $(128)) * $(32)) + (((r64_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_4_ptr) + ((((r64_z / $(8192)) % $(8)) * $(4096)) + (((r64_z / $(64)) % $(128)) * $(32)) + (((r64_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
      r64_value = r64_value.to(tl.bfloat16)
      r64_value = tl.broadcast_to(r64_value, [$(rows)])
      tl.store($(vcat_4_ptr) + r64_z, r64_value)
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

end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceQueryRotationCode

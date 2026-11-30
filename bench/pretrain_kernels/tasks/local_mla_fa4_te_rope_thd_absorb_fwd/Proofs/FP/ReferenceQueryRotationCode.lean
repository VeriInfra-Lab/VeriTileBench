import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceQueryRotationCode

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
  | .evenDirect => ⟨309, 32768, "vmm_1", 196608, "vto_copy_17", 8192, "vmul_17"⟩
  | .oddCross => ⟨314, 32768, "vmm_1", 196608, "vto_copy_18", 8192, "vmul_18"⟩
  | .even => ⟨319, 32768, "vmul_17", 32768, "vmul_18", 32768, "vsub_4"⟩
  | .oddDirect => ⟨324, 32768, "vmm_1", 196608, "vto_copy_17", 8192, "vmul_19"⟩
  | .evenCross => ⟨329, 32768, "vmm_1", 196608, "vto_copy_18", 8192, "vmul_20"⟩
  | .odd => ⟨334, 32768, "vmul_19", 32768, "vmul_20", 32768, "vadd_5"⟩
  | .pack => ⟨339, 65536, "vsub_4", 32768, "vadd_5", 32768, "vcat_5"⟩

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let vadd_5_ptr : RegionName := "vadd_5"
  let vcat_5_ptr : RegionName := "vcat_5"
  let vmm_1_ptr : RegionName := "vmm_1"
  let vmul_17_ptr : RegionName := "vmul_17"
  let vmul_18_ptr : RegionName := "vmul_18"
  let vmul_19_ptr : RegionName := "vmul_19"
  let vmul_20_ptr : RegionName := "vmul_20"
  let vsub_4_ptr : RegionName := "vsub_4"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  match stage with
  | .evenDirect => triton {
      r61_z = tl.arange($(rows))
      r61_value = (tl.load($(vmm_1_ptr) + ((((r61_z / $(32)) % $(128)) * $(1536)) + (((r61_z / $(4096)) % $(8)) * $(192)) + ((r61_z % $(32)) * $(2)) + $(128)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r61_z / $(32)) % $(128)) * $(64)) + (r61_z % $(32))), dtype=tl.bfloat16))
      r61_value = r61_value.to(tl.bfloat16)
      r61_value = tl.broadcast_to(r61_value, [$(rows)])
      tl.store($(vmul_17_ptr) + r61_z, r61_value)
    }
  | .oddCross => triton {
      r62_z = tl.arange($(rows))
      r62_value = (tl.load($(vmm_1_ptr) + ((((r62_z / $(32)) % $(128)) * $(1536)) + (((r62_z / $(4096)) % $(8)) * $(192)) + ((r62_z % $(32)) * $(2)) + $(129)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r62_z / $(32)) % $(128)) * $(64)) + (r62_z % $(32))), dtype=tl.bfloat16))
      r62_value = r62_value.to(tl.bfloat16)
      r62_value = tl.broadcast_to(r62_value, [$(rows)])
      tl.store($(vmul_18_ptr) + r62_z, r62_value)
    }
  | .even => triton {
      r63_z = tl.arange($(rows))
      r63_value = (tl.load($(vmul_17_ptr) + ((((r63_z / $(4096)) % $(8)) * $(4096)) + (((r63_z / $(32)) % $(128)) * $(32)) + (r63_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_18_ptr) + ((((r63_z / $(4096)) % $(8)) * $(4096)) + (((r63_z / $(32)) % $(128)) * $(32)) + (r63_z % $(32))), dtype=tl.bfloat16))
      r63_value = r63_value.to(tl.bfloat16)
      r63_value = tl.broadcast_to(r63_value, [$(rows)])
      tl.store($(vsub_4_ptr) + r63_z, r63_value)
    }
  | .oddDirect => triton {
      r64_z = tl.arange($(rows))
      r64_value = (tl.load($(vmm_1_ptr) + ((((r64_z / $(32)) % $(128)) * $(1536)) + (((r64_z / $(4096)) % $(8)) * $(192)) + ((r64_z % $(32)) * $(2)) + $(129)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r64_z / $(32)) % $(128)) * $(64)) + (r64_z % $(32))), dtype=tl.bfloat16))
      r64_value = r64_value.to(tl.bfloat16)
      r64_value = tl.broadcast_to(r64_value, [$(rows)])
      tl.store($(vmul_19_ptr) + r64_z, r64_value)
    }
  | .evenCross => triton {
      r65_z = tl.arange($(rows))
      r65_value = (tl.load($(vmm_1_ptr) + ((((r65_z / $(32)) % $(128)) * $(1536)) + (((r65_z / $(4096)) % $(8)) * $(192)) + ((r65_z % $(32)) * $(2)) + $(128)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r65_z / $(32)) % $(128)) * $(64)) + (r65_z % $(32))), dtype=tl.bfloat16))
      r65_value = r65_value.to(tl.bfloat16)
      r65_value = tl.broadcast_to(r65_value, [$(rows)])
      tl.store($(vmul_20_ptr) + r65_z, r65_value)
    }
  | .odd => triton {
      r66_z = tl.arange($(rows))
      r66_value = (tl.load($(vmul_19_ptr) + ((((r66_z / $(4096)) % $(8)) * $(4096)) + (((r66_z / $(32)) % $(128)) * $(32)) + (r66_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_20_ptr) + ((((r66_z / $(4096)) % $(8)) * $(4096)) + (((r66_z / $(32)) % $(128)) * $(32)) + (r66_z % $(32))), dtype=tl.bfloat16))
      r66_value = r66_value.to(tl.bfloat16)
      r66_value = tl.broadcast_to(r66_value, [$(rows)])
      tl.store($(vadd_5_ptr) + r66_z, r66_value)
    }
  | .pack => triton {
      r67_z = tl.arange($(rows))
      r67_value = tl.where((r67_z % $(64)) < $(32), tl.load($(vsub_4_ptr) + ((((r67_z / $(8192)) % $(8)) * $(4096)) + (((r67_z / $(64)) % $(128)) * $(32)) + (((r67_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_5_ptr) + ((((r67_z / $(8192)) % $(8)) * $(4096)) + (((r67_z / $(64)) % $(128)) * $(32)) + (((r67_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
      r67_value = r67_value.to(tl.bfloat16)
      r67_value = tl.broadcast_to(r67_value, [$(rows)])
      tl.store($(vcat_5_ptr) + r67_z, r67_value)
    }

theorem source (shifted : Bool) (stage : Stage) :
    (code (layout stage).rows stage).surfaceBody =
      ((SourceLayout.referenceBody shifted).drop (layout stage).offset).take 5 := by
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

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceQueryRotationCode

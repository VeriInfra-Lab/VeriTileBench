import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceRotationCode

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace QueryEvenDirect
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.QueryEvenDirect.code 65536).surfaceBody =
    (Kernels.original.surfaceBody.drop 272).take 5 := rfl

#axiomsClean source
end QueryEvenDirect

namespace QueryOddCross
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.QueryOddCross.code 65536).surfaceBody =
    (Kernels.original.surfaceBody.drop 277).take 5 := rfl

#axiomsClean source
end QueryOddCross

namespace QuerySubtract
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.QuerySubtract.code 65536).surfaceBody =
    (Kernels.original.surfaceBody.drop 282).take 5 := rfl

#axiomsClean source
end QuerySubtract

namespace QueryOddDirect
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.QueryOddDirect.code 65536).surfaceBody =
    (Kernels.original.surfaceBody.drop 287).take 5 := rfl

#axiomsClean source
end QueryOddDirect

namespace QueryEvenCross
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.QueryEvenCross.code 65536).surfaceBody =
    (Kernels.original.surfaceBody.drop 292).take 5 := rfl

#axiomsClean source
end QueryEvenCross

namespace QueryAdd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.QueryAdd.code 65536).surfaceBody =
    (Kernels.original.surfaceBody.drop 297).take 5 := rfl

#axiomsClean source
end QueryAdd

namespace QueryPack
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.QueryPack.code 131072).surfaceBody =
    (Kernels.original.surfaceBody.drop 302).take 5 := rfl

#axiomsClean source
end QueryPack

namespace KeyEvenDirect

def code (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vmul_21_ptr : RegionName := "vmul_21"
  triton {
    r59_z = tl.arange($(rows))
    r59_value = (tl.load($(vmm_2_ptr) + ((((r59_z / $(4096)) % $(2)) * $(40960)) + (((r59_z / $(32)) % $(128)) * $(320)) + ((r59_z % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r59_z / $(32)) % $(128)) * $(64)) + (r59_z % $(32))), dtype=tl.bfloat16))
    r59_value = r59_value.to(tl.bfloat16)
    r59_value = tl.broadcast_to(r59_value, [$(rows)])
    tl.store($(vmul_21_ptr) + r59_z, r59_value)
  }

theorem source :
    (code 8192).surfaceBody = ((Kernels.original.surfaceBody.drop 307).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_21") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0
    | exact Nat.lt_of_lt_of_le (by omega) read1

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_21") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_21" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_21" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyEvenDirect

namespace KeyOddCross

def code (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vmul_22_ptr : RegionName := "vmul_22"
  triton {
    r60_z = tl.arange($(rows))
    r60_value = (tl.load($(vmm_2_ptr) + ((((r60_z / $(4096)) % $(2)) * $(40960)) + (((r60_z / $(32)) % $(128)) * $(320)) + ((r60_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r60_z / $(32)) % $(128)) * $(64)) + (r60_z % $(32))), dtype=tl.bfloat16))
    r60_value = r60_value.to(tl.bfloat16)
    r60_value = tl.broadcast_to(r60_value, [$(rows)])
    tl.store($(vmul_22_ptr) + r60_z, r60_value)
  }

theorem source :
    (code 8192).surfaceBody = ((Kernels.original.surfaceBody.drop 312).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_22") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0
    | exact Nat.lt_of_lt_of_le (by omega) read1

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_22") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_22" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_22" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyOddCross

namespace KeySubtract
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.KeySubtract.code 8192).surfaceBody =
    (Kernels.original.surfaceBody.drop 317).take 5 := rfl

#axiomsClean source
end KeySubtract

namespace KeyOddDirect

def code (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vmul_23_ptr : RegionName := "vmul_23"
  triton {
    r62_z = tl.arange($(rows))
    r62_value = (tl.load($(vmm_2_ptr) + ((((r62_z / $(4096)) % $(2)) * $(40960)) + (((r62_z / $(32)) % $(128)) * $(320)) + ((r62_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r62_z / $(32)) % $(128)) * $(64)) + (r62_z % $(32))), dtype=tl.bfloat16))
    r62_value = r62_value.to(tl.bfloat16)
    r62_value = tl.broadcast_to(r62_value, [$(rows)])
    tl.store($(vmul_23_ptr) + r62_z, r62_value)
  }

theorem source :
    (code 8192).surfaceBody = ((Kernels.original.surfaceBody.drop 322).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_23") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0
    | exact Nat.lt_of_lt_of_le (by omega) read1

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_23") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_23" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_23" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyOddDirect

namespace KeyEvenCross

def code (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vmul_24_ptr : RegionName := "vmul_24"
  triton {
    r63_z = tl.arange($(rows))
    r63_value = (tl.load($(vmm_2_ptr) + ((((r63_z / $(4096)) % $(2)) * $(40960)) + (((r63_z / $(32)) % $(128)) * $(320)) + ((r63_z % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r63_z / $(32)) % $(128)) * $(64)) + (r63_z % $(32))), dtype=tl.bfloat16))
    r63_value = r63_value.to(tl.bfloat16)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(vmul_24_ptr) + r63_z, r63_value)
  }

theorem source :
    (code 8192).surfaceBody = ((Kernels.original.surfaceBody.drop 327).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_24") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0
    | exact Nat.lt_of_lt_of_le (by omega) read1

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_24") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_24" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_24" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyEvenCross

namespace KeyAdd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.KeyAdd.code 8192).surfaceBody =
    (Kernels.original.surfaceBody.drop 332).take 5 := rfl

#axiomsClean source
end KeyAdd

namespace KeyPack
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

theorem source : (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode.KeyPack.code 16384).surfaceBody =
    (Kernels.original.surfaceBody.drop 337).take 5 := rfl

#axiomsClean source
end KeyPack

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceRotationCode

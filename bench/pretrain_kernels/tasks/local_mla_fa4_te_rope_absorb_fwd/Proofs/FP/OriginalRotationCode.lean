import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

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

def code (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vmul_17_ptr : RegionName := "vmul_17"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = (tl.load($(vmm_1_ptr) + ((((r52_z / $(32768)) % $(2)) * $(196608)) + (((r52_z / $(32)) % $(128)) * $(1536)) + (((r52_z / $(4096)) % $(8)) * $(192)) + ((r52_z % $(32)) * $(2)) + $(128)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r52_z / $(32)) % $(128)) * $(64)) + (r52_z % $(32))), dtype=tl.bfloat16))
    r52_value = r52_value.to(tl.bfloat16)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(vmul_17_ptr) + r52_z, r52_value)
  }

theorem source :
    (code 65536).surfaceBody = ((Kernels.original.surfaceBody.drop 272).take 5) := rfl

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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_17") :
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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_17") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_17" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_17" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QueryEvenDirect

namespace QueryOddCross

def code (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vmul_18_ptr : RegionName := "vmul_18"
  triton {
    r53_z = tl.arange($(rows))
    r53_value = (tl.load($(vmm_1_ptr) + ((((r53_z / $(32768)) % $(2)) * $(196608)) + (((r53_z / $(32)) % $(128)) * $(1536)) + (((r53_z / $(4096)) % $(8)) * $(192)) + ((r53_z % $(32)) * $(2)) + $(129)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r53_z / $(32)) % $(128)) * $(64)) + (r53_z % $(32))), dtype=tl.bfloat16))
    r53_value = r53_value.to(tl.bfloat16)
    r53_value = tl.broadcast_to(r53_value, [$(rows)])
    tl.store($(vmul_18_ptr) + r53_z, r53_value)
  }

theorem source :
    (code 65536).surfaceBody = ((Kernels.original.surfaceBody.drop 277).take 5) := rfl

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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_18") :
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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_18") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_18" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_18" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QueryOddCross

namespace QuerySubtract

def code (rows : Nat) : ComputeKernel :=
  let vmul_17_ptr : RegionName := "vmul_17"
  let vmul_18_ptr : RegionName := "vmul_18"
  let vsub_ptr : RegionName := "vsub"
  triton {
    r54_z = tl.arange($(rows))
    r54_value = (tl.load($(vmul_17_ptr) + ((((r54_z / $(32768)) % $(2)) * $(32768)) + (((r54_z / $(4096)) % $(8)) * $(4096)) + (((r54_z / $(32)) % $(128)) * $(32)) + (r54_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_18_ptr) + ((((r54_z / $(32768)) % $(2)) * $(32768)) + (((r54_z / $(4096)) % $(8)) * $(4096)) + (((r54_z / $(32)) % $(128)) * $(32)) + (r54_z % $(32))), dtype=tl.bfloat16))
    r54_value = r54_value.to(tl.bfloat16)
    r54_value = tl.broadcast_to(r54_value, [$(rows)])
    tl.store($(vsub_ptr) + r54_z, r54_value)
  }

theorem source :
    (code 65536).surfaceBody = ((Kernels.original.surfaceBody.drop 282).take 5) := rfl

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
    (fit : rows ≤ 65536) (read0 : 65536 ≤ limits "vmul_17") (read1 : 65536 ≤ limits "vmul_18") (out : rows ≤ limits "vsub") :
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
    (fit : rows ≤ 65536) (read0 : 65536 ≤ limits "vmul_17") (read1 : 65536 ≤ limits "vmul_18") (out : rows ≤ limits "vsub") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vsub" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vsub" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QuerySubtract

namespace QueryOddDirect

def code (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vmul_19_ptr : RegionName := "vmul_19"
  triton {
    r55_z = tl.arange($(rows))
    r55_value = (tl.load($(vmm_1_ptr) + ((((r55_z / $(32768)) % $(2)) * $(196608)) + (((r55_z / $(32)) % $(128)) * $(1536)) + (((r55_z / $(4096)) % $(8)) * $(192)) + ((r55_z % $(32)) * $(2)) + $(129)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r55_z / $(32)) % $(128)) * $(64)) + (r55_z % $(32))), dtype=tl.bfloat16))
    r55_value = r55_value.to(tl.bfloat16)
    r55_value = tl.broadcast_to(r55_value, [$(rows)])
    tl.store($(vmul_19_ptr) + r55_z, r55_value)
  }

theorem source :
    (code 65536).surfaceBody = ((Kernels.original.surfaceBody.drop 287).take 5) := rfl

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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_19") :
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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_19") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_19" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_19" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QueryOddDirect

namespace QueryEvenCross

def code (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vmul_20_ptr : RegionName := "vmul_20"
  triton {
    r56_z = tl.arange($(rows))
    r56_value = (tl.load($(vmm_1_ptr) + ((((r56_z / $(32768)) % $(2)) * $(196608)) + (((r56_z / $(32)) % $(128)) * $(1536)) + (((r56_z / $(4096)) % $(8)) * $(192)) + ((r56_z % $(32)) * $(2)) + $(128)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r56_z / $(32)) % $(128)) * $(64)) + (r56_z % $(32))), dtype=tl.bfloat16))
    r56_value = r56_value.to(tl.bfloat16)
    r56_value = tl.broadcast_to(r56_value, [$(rows)])
    tl.store($(vmul_20_ptr) + r56_z, r56_value)
  }

theorem source :
    (code 65536).surfaceBody = ((Kernels.original.surfaceBody.drop 292).take 5) := rfl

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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_20") :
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
    (fit : rows ≤ 65536) (read0 : 393216 ≤ limits "vmm_1") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_20") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_20" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_20" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QueryEvenCross

namespace QueryAdd

def code (rows : Nat) : ComputeKernel :=
  let vmul_19_ptr : RegionName := "vmul_19"
  let vmul_20_ptr : RegionName := "vmul_20"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    r57_z = tl.arange($(rows))
    r57_value = (tl.load($(vmul_19_ptr) + ((((r57_z / $(32768)) % $(2)) * $(32768)) + (((r57_z / $(4096)) % $(8)) * $(4096)) + (((r57_z / $(32)) % $(128)) * $(32)) + (r57_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_20_ptr) + ((((r57_z / $(32768)) % $(2)) * $(32768)) + (((r57_z / $(4096)) % $(8)) * $(4096)) + (((r57_z / $(32)) % $(128)) * $(32)) + (r57_z % $(32))), dtype=tl.bfloat16))
    r57_value = r57_value.to(tl.bfloat16)
    r57_value = tl.broadcast_to(r57_value, [$(rows)])
    tl.store($(vadd_4_ptr) + r57_z, r57_value)
  }

theorem source :
    (code 65536).surfaceBody = ((Kernels.original.surfaceBody.drop 297).take 5) := rfl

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
    (fit : rows ≤ 65536) (read0 : 65536 ≤ limits "vmul_19") (read1 : 65536 ≤ limits "vmul_20") (out : rows ≤ limits "vadd_4") :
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
    (fit : rows ≤ 65536) (read0 : 65536 ≤ limits "vmul_19") (read1 : 65536 ≤ limits "vmul_20") (out : rows ≤ limits "vadd_4") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vadd_4" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vadd_4" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QueryAdd

namespace QueryPack

def code (rows : Nat) : ComputeKernel :=
  let vsub_ptr : RegionName := "vsub"
  let vadd_4_ptr : RegionName := "vadd_4"
  let vcat_2_ptr : RegionName := "vcat_2"
  triton {
    r58_z = tl.arange($(rows))
    r58_value = tl.where((r58_z % $(64)) < $(32), tl.load($(vsub_ptr) + ((((r58_z / $(65536)) % $(2)) * $(32768)) + (((r58_z / $(8192)) % $(8)) * $(4096)) + (((r58_z / $(64)) % $(128)) * $(32)) + (((r58_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_4_ptr) + ((((r58_z / $(65536)) % $(2)) * $(32768)) + (((r58_z / $(8192)) % $(8)) * $(4096)) + (((r58_z / $(64)) % $(128)) * $(32)) + (((r58_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
    r58_value = r58_value.to(tl.bfloat16)
    r58_value = tl.broadcast_to(r58_value, [$(rows)])
    tl.store($(vcat_2_ptr) + r58_z, r58_value)
  }

theorem source :
    (code 131072).surfaceBody = ((Kernels.original.surfaceBody.drop 302).take 5) := rfl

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
    (fit : rows ≤ 131072) (read0 : 65536 ≤ limits "vsub") (read1 : 65536 ≤ limits "vadd_4") (out : rows ≤ limits "vcat_2") :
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
    (fit : rows ≤ 131072) (read0 : 65536 ≤ limits "vsub") (read1 : 65536 ≤ limits "vadd_4") (out : rows ≤ limits "vcat_2") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vcat_2" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vcat_2" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QueryPack

namespace KeyEvenDirect

def code (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vmul_21_ptr : RegionName := "vmul_21"
  triton {
    r59_z = tl.arange($(rows))
    r59_value = (tl.load($(vmm_2_ptr) + ((((r59_z / $(4096)) % $(2)) * $(73728)) + (((r59_z / $(32)) % $(128)) * $(576)) + ((r59_z % $(32)) * $(2)) + $(512)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r59_z / $(32)) % $(128)) * $(64)) + (r59_z % $(32))), dtype=tl.bfloat16))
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_21") :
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_21") :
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
    r60_value = (tl.load($(vmm_2_ptr) + ((((r60_z / $(4096)) % $(2)) * $(73728)) + (((r60_z / $(32)) % $(128)) * $(576)) + ((r60_z % $(32)) * $(2)) + $(513)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r60_z / $(32)) % $(128)) * $(64)) + (r60_z % $(32))), dtype=tl.bfloat16))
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_22") :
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_22") :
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

def code (rows : Nat) : ComputeKernel :=
  let vmul_21_ptr : RegionName := "vmul_21"
  let vmul_22_ptr : RegionName := "vmul_22"
  let vsub_1_ptr : RegionName := "vsub_1"
  triton {
    r61_z = tl.arange($(rows))
    r61_value = (tl.load($(vmul_21_ptr) + ((((r61_z / $(4096)) % $(2)) * $(4096)) + (((r61_z / $(32)) % $(128)) * $(32)) + (r61_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_22_ptr) + ((((r61_z / $(4096)) % $(2)) * $(4096)) + (((r61_z / $(32)) % $(128)) * $(32)) + (r61_z % $(32))), dtype=tl.bfloat16))
    r61_value = r61_value.to(tl.bfloat16)
    r61_value = tl.broadcast_to(r61_value, [$(rows)])
    tl.store($(vsub_1_ptr) + r61_z, r61_value)
  }

theorem source :
    (code 8192).surfaceBody = ((Kernels.original.surfaceBody.drop 317).take 5) := rfl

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
    (fit : rows ≤ 8192) (read0 : 8192 ≤ limits "vmul_21") (read1 : 8192 ≤ limits "vmul_22") (out : rows ≤ limits "vsub_1") :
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
    (fit : rows ≤ 8192) (read0 : 8192 ≤ limits "vmul_21") (read1 : 8192 ≤ limits "vmul_22") (out : rows ≤ limits "vsub_1") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vsub_1" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vsub_1" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeySubtract

namespace KeyOddDirect

def code (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vmul_23_ptr : RegionName := "vmul_23"
  triton {
    r62_z = tl.arange($(rows))
    r62_value = (tl.load($(vmm_2_ptr) + ((((r62_z / $(4096)) % $(2)) * $(73728)) + (((r62_z / $(32)) % $(128)) * $(576)) + ((r62_z % $(32)) * $(2)) + $(513)), dtype=tl.bfloat16) * tl.load($(vto_copy_17_ptr) + ((((r62_z / $(32)) % $(128)) * $(64)) + (r62_z % $(32))), dtype=tl.bfloat16))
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_23") :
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_17") (out : rows ≤ limits "vmul_23") :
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
    r63_value = (tl.load($(vmm_2_ptr) + ((((r63_z / $(4096)) % $(2)) * $(73728)) + (((r63_z / $(32)) % $(128)) * $(576)) + ((r63_z % $(32)) * $(2)) + $(512)), dtype=tl.bfloat16) * tl.load($(vto_copy_18_ptr) + ((((r63_z / $(32)) % $(128)) * $(64)) + (r63_z % $(32))), dtype=tl.bfloat16))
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_24") :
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
    (fit : rows ≤ 8192) (read0 : 147456 ≤ limits "vmm_2") (read1 : 8192 ≤ limits "vto_copy_18") (out : rows ≤ limits "vmul_24") :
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

def code (rows : Nat) : ComputeKernel :=
  let vmul_23_ptr : RegionName := "vmul_23"
  let vmul_24_ptr : RegionName := "vmul_24"
  let vadd_5_ptr : RegionName := "vadd_5"
  triton {
    r64_z = tl.arange($(rows))
    r64_value = (tl.load($(vmul_23_ptr) + ((((r64_z / $(4096)) % $(2)) * $(4096)) + (((r64_z / $(32)) % $(128)) * $(32)) + (r64_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_24_ptr) + ((((r64_z / $(4096)) % $(2)) * $(4096)) + (((r64_z / $(32)) % $(128)) * $(32)) + (r64_z % $(32))), dtype=tl.bfloat16))
    r64_value = r64_value.to(tl.bfloat16)
    r64_value = tl.broadcast_to(r64_value, [$(rows)])
    tl.store($(vadd_5_ptr) + r64_z, r64_value)
  }

theorem source :
    (code 8192).surfaceBody = ((Kernels.original.surfaceBody.drop 332).take 5) := rfl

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
    (fit : rows ≤ 8192) (read0 : 8192 ≤ limits "vmul_23") (read1 : 8192 ≤ limits "vmul_24") (out : rows ≤ limits "vadd_5") :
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
    (fit : rows ≤ 8192) (read0 : 8192 ≤ limits "vmul_23") (read1 : 8192 ≤ limits "vmul_24") (out : rows ≤ limits "vadd_5") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vadd_5" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vadd_5" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyAdd

namespace KeyPack

def code (rows : Nat) : ComputeKernel :=
  let vsub_1_ptr : RegionName := "vsub_1"
  let vadd_5_ptr : RegionName := "vadd_5"
  let vcat_3_ptr : RegionName := "vcat_3"
  triton {
    r65_z = tl.arange($(rows))
    r65_value = tl.where((r65_z % $(64)) < $(32), tl.load($(vsub_1_ptr) + ((((r65_z / $(8192)) % $(2)) * $(4096)) + (((r65_z / $(64)) % $(128)) * $(32)) + (((r65_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_5_ptr) + ((((r65_z / $(8192)) % $(2)) * $(4096)) + (((r65_z / $(64)) % $(128)) * $(32)) + (((r65_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
    r65_value = r65_value.to(tl.bfloat16)
    r65_value = tl.broadcast_to(r65_value, [$(rows)])
    tl.store($(vcat_3_ptr) + r65_z, r65_value)
  }

theorem source :
    (code 16384).surfaceBody = ((Kernels.original.surfaceBody.drop 337).take 5) := rfl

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
    (fit : rows ≤ 16384) (read0 : 8192 ≤ limits "vsub_1") (read1 : 8192 ≤ limits "vadd_5") (out : rows ≤ limits "vcat_3") :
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
    (fit : rows ≤ 16384) (read0 : 8192 ≤ limits "vsub_1") (read1 : 8192 ≤ limits "vadd_5") (out : rows ≤ limits "vcat_3") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vcat_3" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vcat_3" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyPack

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode

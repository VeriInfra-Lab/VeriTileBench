import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace KeyOdd

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  triton {
    r53_z = tl.arange($(rows))
    r53_value = -tl.load($(candidate_vmm_2_ptr) + ((((r53_z / $(32)) % $(2)) * $(40960)) + (((r53_z / $(64)) % $(128)) * $(320)) + ((r53_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16)
    r53_value = r53_value.to(tl.bfloat16)
    r53_value = tl.broadcast_to(r53_value, [$(rows)])
    tl.store($(candidate_vneg_1_ptr) + r53_z, r53_value)
  }

theorem source :
    (code 8192).surfaceBody = ((Kernels.candidate.surfaceBody.drop 276).take 5) := rfl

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
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "candidate_vmm_2") (out : rows ≤ limits "candidate_vneg_1") :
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

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 8192) (read0 : 81920 ≤ limits "candidate_vmm_2") (out : rows ≤ limits "candidate_vneg_1") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vneg_1" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vneg_1" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyOdd

namespace KeyExchange

def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vstack_1_ptr : RegionName := "candidate_vstack_1"
  triton {
    r54_z = tl.arange($(rows))
    r54_value = tl.where((r54_z % $(2)) < $(1), tl.load($(candidate_vneg_1_ptr) + ((((r54_z / $(128)) % $(128)) * $(64)) + (((r54_z / $(64)) % $(2)) * $(32)) + ((r54_z / $(2)) % $(32))), dtype=tl.bfloat16), tl.load($(candidate_vmm_2_ptr) + ((((r54_z / $(64)) % $(2)) * $(40960)) + (((r54_z / $(128)) % $(128)) * $(320)) + (((r54_z / $(2)) % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16))
    r54_value = r54_value.to(tl.bfloat16)
    r54_value = tl.broadcast_to(r54_value, [$(rows)])
    tl.store($(candidate_vstack_1_ptr) + r54_z, r54_value)
  }

theorem source :
    (code 16384).surfaceBody = ((Kernels.candidate.surfaceBody.drop 281).take 5) := rfl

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
    (fit : rows ≤ 16384) (read0 : 8192 ≤ limits "candidate_vneg_1") (read1 : 81920 ≤ limits "candidate_vmm_2") (out : rows ≤ limits "candidate_vstack_1") :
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
    (fit : rows ≤ 16384) (read0 : 8192 ≤ limits "candidate_vneg_1") (read1 : 81920 ≤ limits "candidate_vmm_2") (out : rows ≤ limits "candidate_vstack_1") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vstack_1" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vstack_1" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyExchange

namespace KeyDirect

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vmul_21_ptr : RegionName := "candidate_vmul_21"
  triton {
    r55_z = tl.arange($(rows))
    r55_value = (tl.load($(candidate_vmm_2_ptr) + ((((r55_z / $(64)) % $(2)) * $(40960)) + (((r55_z / $(128)) % $(128)) * $(320)) + (r55_z % $(64)) + $(256)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_26_ptr) + ((((r55_z / $(128)) % $(128)) * $(64)) + (r55_z % $(64))), dtype=tl.bfloat16))
    r55_value = r55_value.to(tl.bfloat16)
    r55_value = tl.broadcast_to(r55_value, [$(rows)])
    tl.store($(candidate_vmul_21_ptr) + r55_z, r55_value)
  }

theorem source :
    (code 16384).surfaceBody = ((Kernels.candidate.surfaceBody.drop 286).take 5) := rfl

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
    (fit : rows ≤ 16384) (read0 : 81920 ≤ limits "candidate_vmm_2") (read1 : 8192 ≤ limits "candidate_vto_copy_26") (out : rows ≤ limits "candidate_vmul_21") :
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
    (fit : rows ≤ 16384) (read0 : 81920 ≤ limits "candidate_vmm_2") (read1 : 8192 ≤ limits "candidate_vto_copy_26") (out : rows ≤ limits "candidate_vmul_21") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vmul_21" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vmul_21" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyDirect

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode

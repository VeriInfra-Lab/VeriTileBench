import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.Casts

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace WidenKeys

def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  triton {
    r96_z = tl.arange($(rows))
    r96_value = tl.load($(candidate_vto_copy_5_ptr) + ((((r96_z / $(65536)) % $(8)) * $(131072)) + (((r96_z / $(512)) % $(128)) * $(512)) + (r96_z % $(512)) + $(65536)), dtype=tl.bfloat16)
    r96_value = r96_value.to(tl.float32)
    r96_value = tl.broadcast_to(r96_value, [$(rows)])
    tl.store($(candidate_vto_copy_34_ptr) + r96_z, r96_value)
  }

theorem source :
    (code 524288).surfaceBody = ((Kernels.candidate.surfaceBody.drop 515).take 5) := rfl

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
    (fit : rows ≤ 524288) (read0 : 1048576 ≤ limits "candidate_vto_copy_5") (out : rows ≤ limits "candidate_vto_copy_34") :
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
    (fit : rows ≤ 524288) (read0 : 1048576 ≤ limits "candidate_vto_copy_5") (out : rows ≤ limits "candidate_vto_copy_34") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vto_copy_34" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_34" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end WidenKeys

namespace NarrowHeads

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  triton {
    r98_z = tl.arange($(rows))
    r98_value = tl.load($(candidate_vbmm_3_ptr) + ((((r98_z / $(128)) % $(8)) * $(32768)) + (((r98_z / $(1024)) % $(256)) * $(128)) + (r98_z % $(128))), dtype=tl.float32)
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(rows)])
    tl.store($(candidate_vto_copy_35_ptr) + r98_z, r98_value)
  }

theorem source :
    (code 262144).surfaceBody = ((Kernels.candidate.surfaceBody.drop 524).take 5) := rfl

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
    (fit : rows ≤ 262144) (read0 : 262144 ≤ limits "candidate_vbmm_3") (out : rows ≤ limits "candidate_vto_copy_35") :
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
    (fit : rows ≤ 262144) (read0 : 262144 ≤ limits "candidate_vbmm_3") (out : rows ≤ limits "candidate_vto_copy_35") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vto_copy_35" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_35" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end NarrowHeads

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.Casts

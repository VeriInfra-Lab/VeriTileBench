import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceMaskSeed

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let padded := rows + 1
  let vadd_2_ptr : RegionName := "vadd_2"
  let vsub_ptr : RegionName := "vsub"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vsub_1_ptr : RegionName := "vsub_1"
  let vne_ptr : RegionName := "vne"
  triton {
    r32_z = tl.arange($(1))
    r32_value = (tl.load($(vadd_2_ptr) + $(0), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r32_value = tl.broadcast_to(r32_value, [$(1)])
    tl.store($(vsub_ptr) + r32_z, r32_value)
    r33_z = tl.arange($(padded))
    r33_value = tl.where(r33_z < $(1), tl.load($(vsub_ptr) + $(0), dtype=tl.int64), tl.load($(vadd_2_ptr) + ((r33_z - $(1)) % $(rows)), dtype=tl.int64))
    r33_value = tl.broadcast_to(r33_value, [$(padded)])
    tl.store($(vcat_3_ptr) + r33_z, r33_value)
    r34_z = tl.arange($(rows))
    r34_value = (tl.load($(vcat_3_ptr) + (r34_z + $(1)), dtype=tl.int64) - tl.load($(vcat_3_ptr) + r34_z, dtype=tl.int64))
    r34_value = tl.broadcast_to(r34_value, [$(rows)])
    tl.store($(vsub_1_ptr) + r34_z, r34_value)
    r35_z = tl.arange($(rows))
    r35_value = (tl.load($(vsub_1_ptr) + r35_z, dtype=tl.int64) != tl.full([], $(1), dtype=tl.int64))
    r35_value = tl.broadcast_to(r35_value, [$(rows)])
    tl.store($(vne_ptr) + r35_z, r35_value)
  }

theorem source (shifted : Bool) :
    (code 128).surfaceBody = ((SourceLayout.referenceBody shifted).drop 157).take 16 := by
  cases shifted <;> rfl

private def evaluate (M : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run M (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

structure Capacities (rows : Nat) (b : RegionName → Nat) : Prop where
  positions : rows ≤ b "vadd_2"
  basePosition : 1 ≤ b "vsub"
  paddedPositions : rows + 1 ≤ b "vcat_3"
  differences : rows ≤ b "vsub_1"
  flags : rows ≤ b "vne"

private theorem safe (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (positive : 0 < rows) (cap : Capacities rows b) :
    Safety.traceSafeList M b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact positive.trans_le cap.positions
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) cap.basePosition
    | exact i.isLt.trans_le cap.basePosition
    | exact i.isLt.trans_le cap.paddedPositions
    | exact Nat.lt_of_lt_of_le (Nat.mod_lt _ positive) cap.positions
    | have fit := i.isLt
      exact Nat.lt_of_lt_of_le (by omega) cap.paddedPositions
    | exact i.isLt.trans_le cap.differences
    | exact i.isLt.trans_le cap.flags

theorem execute (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (positive : 0 < rows) (cap : Capacities rows b) :
    ∃ t, Trace M b (code rows).surfaceBody s t :=
  ⟨(evaluate M rows s).val, ⟨(evaluate M rows s).property, safe M rows s b positive cap⟩⟩

#axiomsClean source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceMaskSeed

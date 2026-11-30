import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.TrigPrecision
import VeriTile.Triton.Float.IdentityExact
import bench.support.FP.PointwiseScratch
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.NarrowCast

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf model read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (input output : RegionName) (narrow : Bool) : ComputeKernel :=
  match narrow with
  | Bool.false => triton {
      r30_z = tl.arange($(rows))
      r30_value = (tl.load($(input) + ((((r30_z / $(64)) % $(288)) * $(64)) + (r30_z % $(64))), dtype=tl.float32) * 1.0)
      r30_value = r30_value.to(tl.float32)
      r30_value = tl.broadcast_to(r30_value, [$(rows)])
      tl.store($(output) + r30_z, r30_value)
    }
  | Bool.true => triton {
      r30_z = tl.arange($(rows))
      r30_value = tl.load($(input) + ((((r30_z / $(64)) % $(288)) * $(64)) + (r30_z % $(64))), dtype=tl.float32)
      r30_value = r30_value.to(tl.bfloat16)
      r30_value = tl.broadcast_to(r30_value, [$(rows)])
      tl.store($(output) + r30_z, r30_value)
    }

def names (stage : Nat) : Renaming :=
  let stem := "r" ++ toString stage
  ⟨(List.formPerm (["r30_z", stem ++ "_z"] : List RegName))
      |>.trans (List.formPerm (["r30_value", stem ++ "_value"] : List RegName)),
    Equiv.refl _⟩

def evaluate (M : Algebra Word) (rows : Nat) (input output : RegionName) (narrow : Bool) (s : State Word) :
    {t : State Word // run (model M) (code rows input output narrow).surfaceBody s = some t} := by
  cases narrow <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (M : Algebra Word) (rows : Nat) (input output : RegionName) (narrow : Bool) (s : State Word)
    (limits : RegionName → Nat) (read : 18432 ≤ limits input) (write : rows ≤ limits output) :
    Safety.traceSafeList (model M) limits (code rows input output narrow).surfaceBody s := by
  cases narrow <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by omega) read

#axiomsClean evaluate
#axiomsClean safe
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.NarrowCast

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.AngleTrig

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp model read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

open local_mla_fa4_te_rope_thd_absorb_fwd

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (input output : RegionName) (sine : Bool) : ComputeKernel :=
  if sine then triton {
      r25_z = tl.arange($(rows))
      r25_value = tl.sin(tl.load($(input) + ((((r25_z / $(64)) % $(128)) * $(64)) + (r25_z % $(64))), dtype=tl.float32))
      r25_value = r25_value.to(tl.float32)
      r25_value = tl.broadcast_to(r25_value, [$(rows)])
      tl.store($(output) + r25_z, r25_value)
    }
  else triton {
      r23_z = tl.arange($(rows))
      r23_value = tl.cos(tl.load($(input) + ((((r23_z / $(64)) % $(128)) * $(64)) + (r23_z % $(64))), dtype=tl.float32))
      r23_value = r23_value.to(tl.float32)
      r23_value = tl.broadcast_to(r23_value, [$(rows)])
      tl.store($(output) + r23_z, r23_value)
    }

def word (sine : Bool) (a : FP.Value .fp32) : FP.Value .fp32 :=
  if sine then TrigonometricProfile.sine a else TrigonometricProfile.cosine a

theorem reference_source (sine : Bool) :
    (code 8192 "vcat_1" (if sine then "vsin" else "vcos") sine).surfaceBody =
      (Kernels.original.surfaceBody.drop (if sine then 124 else 114)).take 5 := by
  cases sine <;> rfl

def evaluate (M : Algebra Word) (rows : Nat) (input output : RegionName) (sine : Bool) (s : State Word) :
    {t : State Word // run (model M) (code rows input output sine).surfaceBody s = some t} := by
  cases sine <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (M : Algebra Word) (rows : Nat) (input output : RegionName) (sine : Bool) (s : State Word)
    (limits : RegionName → Nat) (read : 8192 ≤ limits input) (write : rows ≤ limits output) :
    Safety.traceSafeList (model M) limits (code rows input output sine).surfaceBody s := by
  cases sine <;>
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

theorem first_row (rest : Algebra Word) (rows : Nat) (input output : RegionName) (sine : Bool)
    (s : State Word) (fits : 64 ≤ rows) (angles : Nat → FP.Value .fp32)
    (data : MemoryAs s input 64 (fun i => fp (angles i))) :
    MemoryAs (evaluate (TrigonometricProfile.primitive rest) rows input output sine s).val output 64
      (fun i => fp (word sine (angles i))) := by
  intro i inside
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  cases sine <;>
    (simp only [evaluate, word]
     rw [dense_at rows _ _ _ i (inside.trans_le fits)]
     simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
       Fin.val_mk, canonical_fp32_load]
     have cell := data i inside
     rw [address, cell, read_fp]
     first
     | rw [TrigonometricProfile.cosine_read rest] <;> rfl
     | rw [TrigonometricProfile.sine_read rest] <;> rfl)

#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first_row
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.AngleTrig

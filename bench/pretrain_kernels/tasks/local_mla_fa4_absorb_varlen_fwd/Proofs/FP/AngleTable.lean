import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.AngleTable

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp model canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where((r22_z % $(64)) < $(32), tl.load($(input) + ((((r22_z / $(64)) % $(128)) * $(32)) + (((r22_z % $(64)) - $(0)) % $(32))), dtype=tl.float32), tl.load($(input) + ((((r22_z / $(64)) % $(128)) * $(32)) + (((r22_z % $(64)) - $(32)) % $(32))), dtype=tl.float32))
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(output) + r22_z, r22_value)
  }

theorem reference_source :
    (code 8192 "vmul_8" "vcat_1").surfaceBody = (Kernels.original.surfaceBody.drop 109).take 5 := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (code rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (limits : RegionName → Nat) (read : 4096 ≤ limits input) (write : rows ≤ limits output) :
    Safety.traceSafeList (model rest) limits (code rows input output).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by omega) read


theorem first_row (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fits : 64 ≤ rows) (angles : MemoryAs s input 32 (fun _ => fp zero32)) :
    MemoryAs (evaluate rest rows input output s).val output 64 (fun _ => fp zero32) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows output _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have row : i / 64 % 128 = 0 := by omega
  have column : i % 64 = i := Nat.mod_eq_of_lt inside
  rw [row, column]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
  by_cases lower : i < 32
  · simp only [lower, decide_true, if_true]
    rw [angles _ (Nat.mod_lt _ (by decide)), read_fp]
    rfl
  · simp only [lower, decide_false, Bool.false_eq_true, if_false]
    rw [angles _ (Nat.mod_lt _ (by decide)), read_fp]
    rfl

#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first_row
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.AngleTable

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceAngleGather

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp model canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vcat_1_ptr : RegionName := "vcat_1"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = tl.where((r25_z % $(64)) < $(32), tl.load($(vbmm_ptr) + (((((r25_z % $(64)) - $(0)) % $(32)) * $(128)) + ((r25_z / $(64)) % $(128))), dtype=tl.float32), tl.load($(vbmm_ptr) + (((((r25_z % $(64)) - $(32)) % $(32)) * $(128)) + ((r25_z / $(64)) % $(128))), dtype=tl.float32))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(vcat_1_ptr) + r25_z, r25_value)
  }

theorem source (shifted : Bool) :
    (code 8192).surfaceBody = ((SourceLayout.referenceBody shifted).drop 122).take 5 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (limits : RegionName → Nat) (read : 4096 ≤ limits "vbmm") (write : rows ≤ limits "vcat_1") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody s := by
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

theorem first_row (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fits : 64 ≤ rows) (angle : Fin 32 → FP.Value .fp32)
    (input : ∀ lane : Fin 32, s.mem "vbmm" (lane.val * 128) = fp (angle lane)) :
    MemoryAs (evaluate rest rows s).val "vcat_1" 64
      (fun i => fp (angle ⟨i % 32, Nat.mod_lt _ (by decide)⟩)) := by
  intro i inside
  let lane : Fin 32 := ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  simp only [evaluate]
  rw [dense_at rows "vcat_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have origin : i / 64 % 128 = 0 := by omega
  have column : i % 64 = i := Nat.mod_eq_of_lt inside
  rw [origin, column]
  by_cases lower : i < 32
  · simp only [lower, decide_true, if_true, Nat.sub_zero, Nat.add_zero]
    rw [input lane, read_fp] <;> rfl
  · have pair : (i - 32) % 32 = i % 32 := by omega
    simp only [lower, decide_false, Bool.false_eq_true, if_false, pair, Nat.add_zero]
    rw [input lane, read_fp] <;> rfl

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first_row

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceAngleGather

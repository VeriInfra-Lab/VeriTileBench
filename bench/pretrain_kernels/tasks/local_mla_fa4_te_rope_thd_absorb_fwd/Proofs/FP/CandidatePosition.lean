import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngles

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidatePosition

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp read_fp model witnessRest canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (shifted : Bool) : ComputeKernel :=
  let candidate_vmul_17_ptr : RegionName := "candidate_vmul_17"
  let candidate_vmul_18_ptr : RegionName := "candidate_vmul_18"
  match shifted with
  | Bool.false => triton {
      r39_z = tl.arange($(rows))
      r39_value = (tl.cast(tl.toReal(((r39_z / $(32)) % $(64))), tl.float32) * tl.load($(candidate_vmul_17_ptr) + (r39_z % $(32)), dtype=tl.float32))
      r39_value = r39_value.to(tl.float32)
      r39_value = tl.broadcast_to(r39_value, [$(rows)])
      tl.store($(candidate_vmul_18_ptr) + r39_z, r39_value)
    }
  | Bool.true => triton {
      r39_z = tl.arange($(rows))
      r39_value = ((2.0 + tl.cast(tl.toReal(((r39_z / $(32)) % $(64))), tl.float32)) * tl.load($(candidate_vmul_17_ptr) + (r39_z % $(32)), dtype=tl.float32))
      r39_value = r39_value.to(tl.float32)
      r39_value = tl.broadcast_to(r39_value, [$(rows)])
      tl.store($(candidate_vmul_18_ptr) + r39_z, r39_value)
    }

theorem source (shifted : Bool) :
    (code 2048 shifted).surfaceBody = SourceLayout.candidatePosition shifted := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (shifted : Bool) (s : State Word) :
    {t : State Word // run (model rest) (code rows shifted).surfaceBody s = some t} := by
  cases shifted <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (rest : Algebra Word) (rows : Nat) (shifted : Bool) (s : State Word)
    (limits : RegionName → Nat) (read : 32 ≤ limits "candidate_vmul_17")
    (out : rows ≤ limits "candidate_vmul_18") :
    Safety.traceSafeList (model rest) limits (code rows shifted).surfaceBody s := by
  cases shifted <;>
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
    | exact i.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) read

def frequency (lane : Fin 32) : FP.Value .fp32 :=
  FP.div .ieeeValue one32 (AngleWords.power lane)

def firstAngle (shifted : Bool) (lane : Fin 32) : FP.Value .fp32 :=
  match shifted with
  | Bool.false => zero32
  | Bool.true => FP.mul .ieeeValue (FP.round .fp32 .ieeeValue 2) (frequency lane)

theorem finite_angles : ∀ (shifted : Bool) (lane : Fin 32), (firstAngle shifted lane).toRat?.isSome = Bool.true := by
  decide +kernel

private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

private theorem addTwo : FP.add .ieeeValue (FP.round .fp32 .ieeeValue 2) zero32 = FP.round .fp32 .ieeeValue 2 := by
  decide +kernel

theorem first_angles (rest : Algebra Word) (rows : Nat) (shifted : Bool) (s : State Word)
    (fits : 32 ≤ rows) (input : OriginLanes s "candidate_vmul_17" frequency) :
    OriginLanes (evaluate (primitive rest) rows shifted s).val "candidate_vmul_18" (firstAngle shifted) := by
  intro i
  have inside := i.isLt
  have row : i.val / 32 % 64 = 0 := by omega
  have column : i.val % 32 = i.val := Nat.mod_eq_of_lt inside
  cases shifted
  · simp only [evaluate]
    rw [dense_at rows "candidate_vmul_18" _ _ i.val (inside.trans_le fits)]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
      Fin.val_mk, canonical_fp32_load]
    rw [row, column, input i, read_fp]
    exact congrArg fp (AngleWords.query_zero_angles i)
  · simp only [evaluate]
    rw [dense_at rows "candidate_vmul_18" _ _ i.val (inside.trans_le fits)]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
      Fin.val_mk, canonical_fp32_load]
    rw [row, column, input i, read_fp, AngleWords.literal_two rest]
    change fp (FP.mul .ieeeValue (FP.add .ieeeValue (FP.round .fp32 .ieeeValue 2) zero32)
      (frequency i)) = fp (firstAngle Bool.true i)
    rw [addTwo]
    rfl

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean finite_angles
#axiomsClean first_angles

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidatePosition

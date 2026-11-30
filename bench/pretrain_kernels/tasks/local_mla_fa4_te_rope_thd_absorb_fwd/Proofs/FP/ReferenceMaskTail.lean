import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceMaskTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (mask16 mask32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs model elementary bf predicate read_predicate oldCausalWord causalOff mapped_literals mask_narrow strict_zero)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where
  | segment
  | causal
  | gate
  | bias

def code (rows : Nat) (stage : Stage) : ComputeKernel :=
  let vcumsum_1_ptr : RegionName := "vcumsum_1"
  let veq_ptr : RegionName := "veq"
  let vtril_ptr : RegionName := "vtril"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  let vwhere_ptr : RegionName := "vwhere"
  match stage with
  | .segment => triton {
      r37_z = tl.arange($(rows))
      r37_value = (tl.load($(vcumsum_1_ptr) + ((r37_z / $(128)) % $(128)), dtype=tl.int64) == tl.load($(vcumsum_1_ptr) + (r37_z % $(128)), dtype=tl.int64))
      r37_value = tl.broadcast_to(r37_value, [$(rows)])
      tl.store($(veq_ptr) + r37_z, r37_value)
    }
  | .causal => triton {
      r38_z = tl.arange($(rows))
      r38_value = tl.where((r38_z % $(128)) <= ((r38_z / $(128)) % $(128)) + $(0), true, false)
      r38_value = tl.broadcast_to(r38_value, [$(rows)])
      tl.store($(vtril_ptr) + r38_z, r38_value)
    }
  | .gate => triton {
      r39_z = tl.arange($(rows))
      r39_value = (tl.load($(veq_ptr) + ((((r39_z / $(128)) % $(128)) * $(128)) + (r39_z % $(128))), dtype=tl.int1) & tl.load($(vtril_ptr) + ((((r39_z / $(128)) % $(128)) * $(128)) + (r39_z % $(128))), dtype=tl.int1))
      r39_value = tl.broadcast_to(r39_value, [$(rows)])
      tl.store($(vbitwise_and_ptr) + r39_z, r39_value)
    }
  | .bias => triton {
      r40_z = tl.arange($(rows))
      r40_value = tl.where(tl.load($(vbitwise_and_ptr) + ((((r40_z / $(128)) % $(128)) * $(128)) + (r40_z % $(128))), dtype=tl.int1), tl.cast(0.0, tl.bfloat16), tl.cast(-338953138925153547590470800371487866880.0, tl.bfloat16))
      r40_value = r40_value.to(tl.bfloat16)
      r40_value = tl.broadcast_to(r40_value, [$(rows)])
      tl.store($(vwhere_ptr) + r40_z, r40_value)
    }

def slice (shifted : Bool) (stage : Stage) : List ComputeStmt :=
  let body := SourceLayout.referenceBody shifted
  match stage with
  | .segment => (body.drop 178).take 4
  | .causal => (body.drop 182).take 4
  | .gate => (body.drop 186).take 4
  | .bias => (body.drop 190).take 5

theorem source (shifted : Bool) (stage : Stage) :
    (code 16384 stage).surfaceBody = slice shifted stage := by
  cases stage <;> cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word) :
    {t : State Word // run (model rest) (code rows stage).surfaceBody s = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

structure Capacity (rows : Nat) (b : RegionName → Nat) : Prop where
  scan : 128 ≤ b "vcumsum_1"
  segment : 16384 ≤ b "veq"
  causal : 16384 ≤ b "vtril"
  gate : 16384 ≤ b "vbitwise_and"
  bias : rows ≤ b "vwhere"
  fit : rows ≤ 16384

theorem safe (rest : Algebra Word) (rows : Nat) (stage : Stage) (s : State Word)
    (b : RegionName → Nat) (cap : Capacity rows b) :
    Safety.traceSafeList (model rest) b (code rows stage).surfaceBody s := by
  cases stage <;>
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
    | exact i.isLt.trans_le cap.bias
    | exact i.isLt.trans_le (cap.fit.trans cap.segment)
    | exact i.isLt.trans_le (cap.fit.trans cap.causal)
    | exact i.isLt.trans_le (cap.fit.trans cap.gate)
    | exact (Nat.mod_lt _ (by decide : 0 < 128)).trans_le cap.scan
    | exact Nat.lt_of_lt_of_le (by omega) cap.segment
    | exact Nat.lt_of_lt_of_le (by omega) cap.causal
    | exact Nat.lt_of_lt_of_le (by omega) cap.gate

private def firstRow (i : Nat) : Bool := decide (i = 0)

theorem segment_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows) :
    (evaluate rest rows .segment s).val.mem "veq" 0 = predicate Bool.true := by
  simp only [evaluate]
  rw [dense_at rows "veq" _ _ 0 positive]
  simp [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, numericEq, numericLe, numericLt, natLe, natLt, Fin.val_mk,
    predicate]

theorem causal (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 128 ≤ rows) :
    MemoryAs (evaluate rest rows .causal s).val "vtril" 128 (fun i => predicate (firstRow i)) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "vtril" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have row : i / 128 % 128 = 0 := by omega
  rw [row, Nat.mod_eq_of_lt inside]
  simp [firstRow, predicate]

theorem gate (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 128 ≤ rows)
    (seg : s.mem "veq" 0 = predicate Bool.true)
    (triangle : MemoryAs s "vtril" 128 (fun i => predicate (firstRow i))) :
    MemoryAs (evaluate rest rows .gate s).val "vbitwise_and" 128 (fun i => predicate (firstRow i)) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "vbitwise_and" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have address : i / 128 % 128 * 128 + i % 128 = i := by omega
  rw [address, triangle i inside, read_predicate]
  by_cases zero : i = 0
  · subst i
    rw [seg, read_predicate]
    rfl
  · simp [firstRow, zero, predicate]

theorem bias (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 128 ≤ rows)
    (mask : MemoryAs s "vbitwise_and" 128 (fun i => predicate (firstRow i))) :
    MemoryAs (evaluate rest rows .bias s).val "vwhere" 128 (fun i => bf (oldCausalWord i)) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "vwhere" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have row : i / 128 % 128 = 0 := by omega
  have col := Nat.mod_eq_of_lt inside
  have address : i / 128 % 128 * 128 + i % 128 = i := by omega
  simp only [address, mask i inside, read_predicate]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.1, (mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  have zeroWord : (model rest).cast none .real .bf16 (store32 zero32) = store16 plus16 :=
    (FP.FA4MLA.narrow32 (elementary rest) none zero32).trans (congrArg store16 strict_zero.2.2.2.2.2.2.1)
  have maskWord : (model rest).cast none .real .bf16 (store32 mask32) = store16 mask16 :=
    (FP.FA4MLA.narrow32 (elementary rest) none mask32).trans (congrArg store16 mask_narrow)
  rw [VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.cast_same rest, zeroWord, maskWord]
  unfold oldCausalWord causalOff firstRow
  rw [row, col]
  by_cases zero : i = 0
  · subst i
    simp [bf]
  · have positive : ((0 : Nat) : Int) < (i : Int) := by omega
    have positiveIndex : 0 < i := by omega
    simp [zero, positive, positiveIndex, bf]

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean segment_zero
#axiomsClean causal
#axiomsClean gate
#axiomsClean bias

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceMaskTail

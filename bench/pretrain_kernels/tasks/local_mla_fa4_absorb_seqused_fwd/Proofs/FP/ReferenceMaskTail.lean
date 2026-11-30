import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceMaskTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (mask16 mask32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs model elementary bf predicate read_predicate mapped_literals mask_narrow strict_zero)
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
      r34_z = tl.arange($(rows))
      r34_value = (tl.load($(vcumsum_1_ptr) + ((r34_z / $(288)) % $(288)), dtype=tl.int64) == tl.load($(vcumsum_1_ptr) + (r34_z % $(288)), dtype=tl.int64))
      r34_value = tl.broadcast_to(r34_value, [$(rows)])
      tl.store($(veq_ptr) + r34_z, r34_value)
    }
  | .causal => triton {
      r35_z = tl.arange($(rows))
      r35_value = tl.where((r35_z % $(288)) <= ((r35_z / $(288)) % $(288)) + $(0), true, false)
      r35_value = tl.broadcast_to(r35_value, [$(rows)])
      tl.store($(vtril_ptr) + r35_z, r35_value)
    }
  | .gate => triton {
      r36_z = tl.arange($(rows))
      r36_value = (tl.load($(veq_ptr) + ((((r36_z / $(288)) % $(288)) * $(288)) + (r36_z % $(288))), dtype=tl.int1) & tl.load($(vtril_ptr) + ((((r36_z / $(288)) % $(288)) * $(288)) + (r36_z % $(288))), dtype=tl.int1))
      r36_value = tl.broadcast_to(r36_value, [$(rows)])
      tl.store($(vbitwise_and_ptr) + r36_z, r36_value)
    }
  | .bias => triton {
      r37_z = tl.arange($(rows))
      r37_value = tl.where(tl.load($(vbitwise_and_ptr) + ((((r37_z / $(288)) % $(288)) * $(288)) + (r37_z % $(288))), dtype=tl.int1), tl.cast(0.0, tl.bfloat16), tl.cast(-338953138925153547590470800371487866880.0, tl.bfloat16))
      r37_value = r37_value.to(tl.bfloat16)
      r37_value = tl.broadcast_to(r37_value, [$(rows)])
      tl.store($(vwhere_ptr) + r37_z, r37_value)
    }

def slice (stage : Stage) : List ComputeStmt :=
  let body := Kernels.original.surfaceBody
  match stage with
  | .segment => (body.drop 165).take 4
  | .causal => (body.drop 169).take 4
  | .gate => (body.drop 173).take 4
  | .bias => (body.drop 177).take 5

theorem source (stage : Stage) :
    (code 82944 stage).surfaceBody = slice stage := by
  cases stage <;> rfl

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
  scan : 288 ≤ b "vcumsum_1"
  segment : 82944 ≤ b "veq"
  causal : 82944 ≤ b "vtril"
  gate : 82944 ≤ b "vbitwise_and"
  bias : rows ≤ b "vwhere"
  fit : rows ≤ 82944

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
    | exact (Nat.mod_lt _ (by decide : 0 < 288)).trans_le cap.scan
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

theorem causal (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 288 ≤ rows) :
    MemoryAs (evaluate rest rows .causal s).val "vtril" 288 (fun i => predicate (firstRow i)) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "vtril" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have row : i / 288 % 288 = 0 := by omega
  rw [row, Nat.mod_eq_of_lt inside]
  simp [firstRow, predicate]

theorem gate (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 288 ≤ rows)
    (seg : s.mem "veq" 0 = predicate Bool.true)
    (triangle : MemoryAs s "vtril" 288 (fun i => predicate (firstRow i))) :
    MemoryAs (evaluate rest rows .gate s).val "vbitwise_and" 288 (fun i => predicate (firstRow i)) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "vbitwise_and" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have address : i / 288 % 288 * 288 + i % 288 = i := by omega
  rw [address, triangle i inside, read_predicate]
  by_cases zero : i = 0
  · subst i
    rw [seg, read_predicate]
    rfl
  · simp [firstRow, zero, predicate]

theorem bias (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 288 ≤ rows)
    (mask : MemoryAs s "vbitwise_and" 288 (fun i => predicate (firstRow i))) :
    MemoryAs (evaluate rest rows .bias s).val "vwhere" 288 (fun i => bf (if i = 0 then plus16 else mask16)) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows "vwhere" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have row : i / 288 % 288 = 0 := by omega
  have col := Nat.mod_eq_of_lt inside
  have address : i / 288 % 288 * 288 + i % 288 = i := by omega
  simp only [address, mask i inside, read_predicate]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.1, (mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  have zeroWord : (model rest).cast none .real .bf16 (store32 zero32) = store16 plus16 :=
    (FP.FA4MLA.narrow32 (elementary rest) none zero32).trans (congrArg store16 strict_zero.2.2.2.2.2.2.1)
  have maskWord : (model rest).cast none .real .bf16 (store32 mask32) = store16 mask16 :=
    (FP.FA4MLA.narrow32 (elementary rest) none mask32).trans (congrArg store16 mask_narrow)
  rw [VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.cast_same rest, zeroWord, maskWord]
  by_cases hit : i = 0 <;> simp [firstRow, hit, bf]

theorem bias_values (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Nat) (hi : i < rows) :
    (evaluate rest rows .bias s).val.mem "vwhere" i = bf plus16 ∨
      (evaluate rest rows .bias s).val.mem "vwhere" i = bf mask16 := by
  simp only [evaluate]
  rw [dense_at rows "vwhere" _ _ i hi]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.1, (mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  have zeroWord : (model rest).cast none .real .bf16 (store32 zero32) = store16 plus16 :=
    (FP.FA4MLA.narrow32 (elementary rest) none zero32).trans (congrArg store16 strict_zero.2.2.2.2.2.2.1)
  have maskWord : (model rest).cast none .real .bf16 (store32 mask32) = store16 mask16 :=
    (FP.FA4MLA.narrow32 (elementary rest) none mask32).trans (congrArg store16 mask_narrow)
  rw [VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.cast_same rest, zeroWord, maskWord]
  split <;> simp [bf]
#axiomsClean bias_values

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean segment_zero
#axiomsClean causal
#axiomsClean gate
#axiomsClean bias

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceMaskTail

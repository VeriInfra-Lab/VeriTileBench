import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RowSumStage

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def epsilon : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue (1 / 100000000000000000000)

private theorem epsilon_literal (rest : Algebra Word) (p : Option ComputeDType) (d : FloatDType) :
    (model rest).literal p d (0.00000000000000000001 : ℝ) = store32 epsilon := by
  simp only [model, withWitnessSigmoid, arithmeticModel, literalModel, epsilon]
  norm_num

def denominatorSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
  r5_z = tl.arange($(rows))
  r5_value = (tl.load($(input) + r5_z, dtype=tl.float32) + 0.00000000000000000001)
  r5_value = r5_value.to(tl.float32)
  r5_value = tl.broadcast_to(r5_value, [$(rows)])
  tl.store($(output) + r5_z, r5_value)
}

theorem original_denominator_source :
    original5.surfaceBody = (denominatorSource 32 "vsum_1" "vadd").surfaceBody := rfl

theorem candidate_denominator_source :
    candidate5.surfaceBody = (denominatorSource 32 "candidate_vsum_1" "candidate_vadd").surfaceBody := rfl

def denominatorRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (denominatorSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [denominatorSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity, epsilon_literal]
  rfl

theorem denominator_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (denominatorSource rows input output).surfaceBody s := by
  simp [denominatorSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, Broadcast.leftIndex,
    Broadcast.rightIndex, Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs,
    load_fp32, cast_real_identity, epsilon_literal]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem denominator_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (denominatorRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [denominatorRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem denominator_values (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32) (row : Nat) (inside : row < rows)
    (read : s.mem input row = Cell.mk .real (store32 (values row))) :
    (denominatorRun rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (FP.add .ieeeValue (values row) epsilon)) := by
  simp only [denominatorRun]
  rw [PointwiseScratch.dense_at rows output _ _ row inside]
  dsimp only
  rw [read]
  rfl

def normalizationSource (elements : Nat) (input denominator output : RegionName) : ComputeKernel :=
  triton {
    r6_z = tl.arange($(elements))
    r6_value = (tl.load($(input) + ((((r6_z / $(16)) % $(32)) * $(16)) + (r6_z % $(16))), dtype=tl.float32) / tl.load($(denominator) + ((r6_z / $(16)) % $(32)), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(elements)])
    tl.store($(output) + r6_z, r6_value)
  }

theorem original_normalization_source :
    original6.surfaceBody = (normalizationSource 512 "vsigmoid" "vadd" "vdiv").surfaceBody := rfl

theorem candidate_normalization_source :
    candidate6.surfaceBody = (normalizationSource 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv").surfaceBody := rfl

def normalizationRun (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (normalizationSource elements input denominator output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [normalizationSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem normalization_safe (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (denominatorBound : 32 ≤ bounds denominator) (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (normalizationSource elements input denominator output).surfaceBody s := by
  simp [normalizationSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod,
    bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat, Region.cast, store,
    State.scatter_regs, load_fp32, cast_real_identity]
  refine ⟨⟨?_, ?_⟩, fun i => i.isLt.trans_le outputBound⟩
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact (Nat.mod_lt _ (by decide : 0 < 32)).trans_le denominatorBound

theorem normalization_frame (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (normalizationRun rest elements input denominator output s).val.mem r off = s.mem r off := by
  simp only [normalizationRun]
  exact DenseRoundtrip.dense_frame elements output _ _ r off outside

theorem normalization_values (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName)
    (s : State Word) (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (top bottom : FP.Value .fp32)
    (readInput : s.mem input off = Cell.mk .real (store32 top))
    (readDenominator : s.mem denominator (off / 16) = Cell.mk .real (store32 bottom)) :
    (normalizationRun rest elements input denominator output s).val.mem output off =
      Cell.mk .real (store32 (FP.div .ieeeValue top bottom)) := by
  simp only [normalizationRun]
  rw [PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  have row : off / 16 % 32 = off / 16 := Nat.mod_eq_of_lt (by omega)
  have index : off / 16 * 16 + off % 16 = off := by omega
  rw [row, index, readInput, readDenominator]
  rfl

#axiomsClean original_denominator_source
#axiomsClean candidate_denominator_source
#axiomsClean denominator_safe
#axiomsClean denominator_frame
#axiomsClean denominator_values
#axiomsClean original_normalization_source
#axiomsClean candidate_normalization_source
#axiomsClean normalization_safe
#axiomsClean normalization_frame
#axiomsClean normalization_values

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward

import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

private theorem contiguous_offset (offset stride blocks : Nat) (pos : 0 < stride)
    (inside : offset < stride * blocks) : offset / stride % blocks * stride + offset % stride = offset := by
  rw [Nat.mod_eq_of_lt (by
    apply (Nat.div_lt_iff_lt_mul pos).2
    simpa only [Nat.mul_comm] using inside)]
  exact Nat.div_add_mod' offset stride

def presentSource (elements : Nat) (input output : RegionName) : ComputeKernel := triton {
    r13_z = tl.arange($(elements))
    r13_value = (tl.load($(input) + ((((r13_z / $(16)) % $(32)) * $(16)) + (r13_z % $(16))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r13_value = tl.broadcast_to(r13_value, [$(elements)])
    tl.store($(output) + r13_z, r13_value)
  }

theorem original_present_source :
    original13.surfaceBody = (presentSource 512 "vscatter" "vto_copy_2").surfaceBody := rfl

theorem candidate_present_source :
    candidate13.surfaceBody = (presentSource 512 "candidate_vscatter" "candidate_vto_copy_2").surfaceBody := rfl

def presentRun (rest : Algebra Word) (elements : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (presentSource elements input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [presentSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem present_safe (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (presentSource elements input output).surfaceBody s := by
  simp [presentSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem present_frame (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (presentRun rest elements input output s).val.mem r off = s.mem r off := by
  simp only [presentRun]
  exact DenseRoundtrip.dense_frame elements output _ _ r off outside

#axiomsClean original_present_source
#axiomsClean candidate_present_source
#axiomsClean present_safe
#axiomsClean present_frame

def activeSource (elements : Nat) (input output : RegionName) : ComputeKernel := triton {
    r14_z = tl.arange($(elements))
    r14_value = (~ tl.load($(input) + ((((r14_z / $(8)) % $(4)) * $(8)) + (r14_z % $(8))), dtype=tl.int1))
    r14_value = tl.broadcast_to(r14_value, [$(elements)])
    tl.store($(output) + r14_z, r14_value)
  }

theorem original_active_source :
    original14.surfaceBody = (activeSource 32 "vge" "vbitwise_not").surfaceBody := rfl

theorem candidate_active_source :
    candidate14.surfaceBody = (activeSource 32 "candidate_vge" "candidate_vbitwise_not").surfaceBody := rfl

def activeRun (rest : Algebra Word) (elements : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (activeSource elements input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [activeSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem active_safe (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 32 ≤ bounds input)
    (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (activeSource elements input output).surfaceBody s := by
  simp [activeSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem active_frame (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (activeRun rest elements input output s).val.mem r off = s.mem r off := by
  simp only [activeRun]
  exact DenseRoundtrip.dense_frame elements output _ _ r off outside

#axiomsClean original_active_source
#axiomsClean candidate_active_source
#axiomsClean active_safe
#axiomsClean active_frame

def routingSource (elements : Nat) (sorted active output : RegionName) : ComputeKernel := triton {
    r15_z = tl.arange($(elements))
    r15_value = (tl.load($(sorted) + ((((r15_z / $(16)) % $(32)) * $(16)) + (r15_z % $(16))), dtype=tl.int1) & tl.load($(active) + ((r15_z / $(16)) % $(32)), dtype=tl.int1))
    r15_value = tl.broadcast_to(r15_value, [$(elements)])
    tl.store($(output) + r15_z, r15_value)
  }

theorem original_routing_source :
    original15.surfaceBody = (routingSource 512 "vto_copy_2" "vbitwise_not" "vbitwise_and").surfaceBody := rfl

theorem candidate_routing_source :
    candidate15.surfaceBody = (routingSource 512 "candidate_vto_copy_2" "candidate_vbitwise_not" "candidate_vmul").surfaceBody := rfl

def routingRun (rest : Algebra Word) (elements : Nat) (sorted active output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (routingSource elements sorted active output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [routingSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem routing_safe (rest : Algebra Word) (elements : Nat) (sorted active output : RegionName)
    (bounds : RegionName → Nat) (sortedBound : 512 ≤ bounds sorted) (activeBound : 32 ≤ bounds active)
    (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (routingSource elements sorted active output).surfaceBody s := by
  simp [routingSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  refine ⟨⟨?_, ?_⟩, fun i => i.isLt.trans_le outputBound⟩
  · intro i
    apply Nat.lt_of_lt_of_le _ sortedBound
    omega
  · intro i
    exact (Nat.mod_lt _ (by decide : 0 < 32)).trans_le activeBound

theorem routing_frame (rest : Algebra Word) (elements : Nat) (sorted active output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (routingRun rest elements sorted active output s).val.mem r off = s.mem r off := by
  simp only [routingRun]
  exact DenseRoundtrip.dense_frame elements output _ _ r off outside

#axiomsClean original_routing_source
#axiomsClean candidate_routing_source
#axiomsClean routing_safe
#axiomsClean routing_frame

def selectedScoreSource (elements : Nat) (input active output : RegionName) : ComputeKernel := triton {
    r16_z = tl.arange($(elements))
    r16_value = (tl.load($(input) + ((((r16_z / $(16)) % $(32)) * $(16)) + (r16_z % $(16))), dtype=tl.float32) * tl.where(tl.load($(active) + ((r16_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(elements)])
    tl.store($(output) + r16_z, r16_value)
  }

theorem original_selectedScore_source :
    original16.surfaceBody = (selectedScoreSource 512 "vdiv" "vbitwise_not" "vmul").surfaceBody := rfl

theorem candidate_selectedScore_source :
    candidate16.surfaceBody = (selectedScoreSource 512 "candidate_vdiv" "candidate_vbitwise_not" "candidate_vmul_1").surfaceBody := rfl

def selectedScoreRun (rest : Algebra Word) (elements : Nat) (input active output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (selectedScoreSource elements input active output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [selectedScoreSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem selectedScore_safe (rest : Algebra Word) (elements : Nat) (input active output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (activeBound : 32 ≤ bounds active)
    (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (selectedScoreSource elements input active output).surfaceBody s := by
  simp [selectedScoreSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  refine ⟨⟨?_, ?_⟩, fun i => i.isLt.trans_le outputBound⟩
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact (Nat.mod_lt _ (by decide : 0 < 32)).trans_le activeBound

theorem selectedScore_frame (rest : Algebra Word) (elements : Nat) (input active output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (selectedScoreRun rest elements input active output s).val.mem r off = s.mem r off := by
  simp only [selectedScoreRun]
  exact DenseRoundtrip.dense_frame elements output _ _ r off outside

#axiomsClean original_selectedScore_source
#axiomsClean candidate_selectedScore_source
#axiomsClean selectedScore_safe
#axiomsClean selectedScore_frame

theorem present_value (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (s : State Word) (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (value : Int) (raw : s.mem input off = Cell.mk .int value) :
    (presentRun rest elements input output s).val.mem output off = Cell.mk .bool (decide (value ≠ 0)) := by
  simp only [presentRun]
  rw [PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  simp only [contiguous_offset off 16 32 (by decide) (inside.trans_le fit), raw, Cell.read_same]
  by_cases h : value = 0 <;> simp [h]

theorem active_value (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (s : State Word) (fit : elements ≤ 32) (off : Nat) (inside : off < elements)
    (value : Bool) (raw : s.mem input off = Cell.mk .bool value) :
    (activeRun rest elements input output s).val.mem output off = Cell.mk .bool (!value) := by
  simp only [activeRun]
  rw [PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  simp only [contiguous_offset off 8 4 (by decide) (inside.trans_le fit), raw, Cell.read_same]

theorem routing_value (rest : Algebra Word) (elements : Nat) (sorted active output : RegionName)
    (s : State Word) (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (chosen enabled : Bool) (route : s.mem sorted off = Cell.mk .bool chosen)
    (mask : s.mem active (off / 16) = Cell.mk .bool enabled) :
    (routingRun rest elements sorted active output s).val.mem output off =
      Cell.mk .bool (chosen && enabled) := by
  simp only [routingRun]
  rw [PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  have row : off / 16 % 32 = off / 16 := Nat.mod_eq_of_lt (by omega)
  simp only [row, Nat.div_add_mod', route, mask, Cell.read_same]

private theorem literal_zero_word (rest : Algebra Word) (p : Option ComputeDType) :
    ((model rest).literal p .real 0).f32 = FP.Value.zero .fp32 := by
  simp [model, withWitnessSigmoid, arithmeticModel, literalModel, PermuteProbabilityPair.model,
    PermutePair.profile, store32]
  norm_num

private theorem literal_one_word (rest : Algebra Word) (p : Option ComputeDType) :
    ((model rest).literal p .real 1).f32 = FP.Value.ofBits .fp32 0x3f800000 := by
  simp only [model, withWitnessSigmoid, arithmeticModel, literalModel, if_pos rfl, if_true]
  decide +kernel

private theorem mul_words (rest : Algebra Word) (a b : Word) :
    (model rest).binary (some .fp32) .real .mul a b = store32 (FP.mul .ieeeValue a.f32 b.f32) := rfl

theorem selectedScore_value (rest : Algebra Word) (elements : Nat) (input active output : RegionName)
    (s : State Word) (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (value : FP.Value .fp32) (enabled : Bool)
    (word : s.mem input off = Cell.mk .real (store32 value))
    (mask : s.mem active (off / 16) = Cell.mk .bool enabled) :
    (selectedScoreRun rest elements input active output s).val.mem output off =
      Cell.mk .real (store32 (FP.mul .ieeeValue value
        (if enabled then FP.Value.ofBits .fp32 0x3f800000 else FP.Value.zero .fp32))) := by
  simp only [selectedScoreRun]
  rw [PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  have row : off / 16 % 32 = off / 16 := Nat.mod_eq_of_lt (by omega)
  have zeroLiteral : (0.0 : ℝ) = 0 := by norm_num
  have oneLiteral : (1.0 : ℝ) = 1 := by norm_num
  simp only [row, Nat.div_add_mod', word, mask, ComputeDType.eraseDType, Cell.read_same, mul_words,
    zeroLiteral, oneLiteral]
  cases enabled <;>
    simp [literal_zero_word, literal_one_word, store32]

#axiomsClean present_value
#axiomsClean active_value
#axiomsClean routing_value
#axiomsClean selectedScore_value

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward

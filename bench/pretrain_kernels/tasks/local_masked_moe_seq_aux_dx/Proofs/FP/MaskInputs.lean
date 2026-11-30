import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def nanSource (count : Nat) (output : RegionName) : ComputeKernel := triton {
  r0_z = tl.arange($(count))
  r0_value = tl.bitcast(tl.cast($(2143289344), tl.uint32), tl.float32)
  tl.store($(output) + r0_z, r0_value)
}

theorem original_nan_source :
    original0.surfaceBody = (nanSource 1 "literal_nan").surfaceBody := rfl

theorem candidate_nan_source :
    candidate0.surfaceBody = (nanSource 1 "candidate_literal_nan").surfaceBody := rfl

def nanRun (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (nanSource count output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [nanSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, integralMod,
    ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem nan_safe (rest : Algebra Word) (count : Nat) (output : RegionName)
    (bounds : RegionName → Nat) (outputBound : count ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (nanSource count output).surfaceBody s := by
  simp [nanSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric,
    integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs]
  intro i
  exact i.isLt.trans_le outputBound

theorem nan_frame (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ count ≤ off) :
    (nanRun rest count output s).val.mem r off = s.mem r off := by
  simp only [nanRun]
  exact DenseRoundtrip.dense_frame count output _ _ r off outside

def lengthSource (count : Nat) (output : RegionName) : ComputeKernel :=
  let lengths : RegionName := "constantf1ebabb642"
  triton {
    r1_z = tl.arange($(count))
    r1_value = (tl.cast((r1_z % $(8)), tl.int64) >= tl.load($(lengths) + ((r1_z / $(8)) % $(4)), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(count)])
    tl.store($(output) + r1_z, r1_value)
  }

theorem original_length_source :
    original1.surfaceBody = (lengthSource 32 "vge").surfaceBody := rfl

theorem candidate_length_source :
    candidate1.surfaceBody = (lengthSource 32 "candidate_vge").surfaceBody := rfl

def lengthRun (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (lengthSource count output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [lengthSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLe, integralFloorDiv, integralMod, bop, Broadcast.leftIndex,
    Broadcast.rightIndex, Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem length_safe (rest : Algebra Word) (count : Nat) (output : RegionName)
    (bounds : RegionName → Nat) (lengthsBound : 4 ≤ bounds "constantf1ebabb642")
    (outputBound : count ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (lengthSource count output).surfaceBody s := by
  simp [lengthSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric,
    numericLe, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  exact ⟨fun i => (Nat.mod_lt _ (by decide : 0 < 4)).trans_le lengthsBound,
    fun i => i.isLt.trans_le outputBound⟩

theorem length_frame (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ count ≤ off) :
    (lengthRun rest count output s).val.mem r off = s.mem r off := by
  simp only [lengthRun]
  exact DenseRoundtrip.dense_frame count output _ _ r off outside

theorem length_value (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word)
    (raw : ∀ i < 4, s.mem "constantf1ebabb642" i = Cell.mk .int (lengths i))
    (off : Nat) (inside : off < count) :
    (lengthRun rest count output s).val.mem output off =
      Cell.mk .bool (decide (lengths (off / 8 % 4) ≤ (off % 8 : Nat))) := by
  simp only [lengthRun]
  rw [PointwiseScratch.dense_at count output _ _ off inside]
  dsimp only
  simp only [raw _ (Nat.mod_lt _ (by decide : 0 < 4)), Cell.read_same]
  rfl

def zeroSource (count : Nat) (output : RegionName) : ComputeKernel := triton {
  r11_z = tl.arange($(count))
  r11_value = tl.full([], $(0), dtype=tl.int64)
  r11_value = tl.broadcast_to(r11_value, [$(count)])
  tl.store($(output) + r11_z, r11_value)
}

theorem original_zero_source :
    original11.surfaceBody = (zeroSource 512 "vto_copy_1").surfaceBody := rfl

theorem candidate_zero_source :
    candidate11.surfaceBody = (zeroSource 512 "candidate_vto_copy_1").surfaceBody := rfl

def zeroRun (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (zeroSource count output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [zeroSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem zero_safe (rest : Algebra Word) (count : Nat) (output : RegionName)
    (bounds : RegionName → Nat) (outputBound : count ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (zeroSource count output).surfaceBody s := by
  simp [zeroSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg,
    numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs]
  intro i
  exact i.isLt.trans_le outputBound

theorem zero_value (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word)
    (off : Nat) (inside : off < count) :
    (zeroRun rest count output s).val.mem output off = Cell.mk .int 0 := by
  simp only [zeroRun]
  exact PointwiseScratch.dense_at count output _ _ off inside

theorem zero_frame (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ count ≤ off) :
    (zeroRun rest count output s).val.mem r off = s.mem r off := by
  simp only [zeroRun]
  exact DenseRoundtrip.dense_frame count output _ _ r off outside

#axiomsClean original_nan_source
#axiomsClean candidate_nan_source
#axiomsClean nan_safe
#axiomsClean nan_frame
#axiomsClean original_length_source
#axiomsClean candidate_length_source
#axiomsClean length_safe
#axiomsClean length_frame
#axiomsClean length_value
#axiomsClean original_zero_source
#axiomsClean candidate_zero_source
#axiomsClean zero_safe
#axiomsClean zero_value
#axiomsClean zero_frame

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward

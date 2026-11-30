import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Sample
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def sigmoidSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
  r3_z = tl.arange($(rows))
  r3_value = tl.sigmoid(tl.load($(input) + ((((r3_z / $(16)) % $(32)) * $(16)) + (r3_z % $(16))), dtype=tl.float32))
  r3_value = r3_value.to(tl.float32)
  r3_value = tl.broadcast_to(r3_value, [$(rows)])
  tl.store($(output) + r3_z, r3_value)
}

theorem original_sigmoid_source :
    original3.surfaceBody = (sigmoidSource 512 "vto_copy" "vsigmoid").surfaceBody := rfl

theorem candidate_sigmoid_source :
    candidate3.surfaceBody = (sigmoidSource 512 "candidate_vto_copy" "candidate_vsigmoid").surfaceBody := rfl

def sigmoidRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (withWitnessSigmoid rest) (sigmoidSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [sigmoidSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem sigmoid_run_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (outputBound : rows ≤ bounds output)
    (s : State Word) :
    Safety.traceSafeList (withWitnessSigmoid rest) bounds (sigmoidSource rows input output).surfaceBody s := by
  simp [sigmoidSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    change i.val / 16 % 32 * 16 + i.val % 16 < 512
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem sigmoid_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (sigmoidRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [sigmoidRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem sigmoid_values (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fit : rows ≤ 512)
    (load : ∀ value, rest.fp32Load value = value)
    (cast : ∀ p value, rest.cast p .real .real value = value)
    (sigmoidInput : ∀ i < 512, s.mem input i =
      Cell.mk .real (store32 (FP.cast .fp32 .ieeeValue (logitsWord i))))
    (i : Nat) (inside : i < rows) :
    (sigmoidRun rest rows input output s).val.mem output i =
      Cell.mk .real (store32 (witnessSigmoid i)) := by
  simp only [sigmoidRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  have index : i / 16 % 32 * 16 + i % 16 = i := by
    rw [Nat.mod_eq_of_lt (show i / 16 < 32 by omega)]
    omega
  rw [index, sigmoidInput i (inside.trans_le fit)]
  have narrowed (p : Option ComputeDType) (value : Word) :
      (withWitnessSigmoid rest).cast p .real .real value = value := cast p value
  have loaded (value : Word) :
      (withWitnessSigmoid rest).fp32Load value = value := load value
  simp only [Cell.read_same, narrowed, loaded, witness_sigmoid_eval]

#axiomsClean original_sigmoid_source
#axiomsClean candidate_sigmoid_source
#axiomsClean sigmoid_run_safe
#axiomsClean sigmoid_frame
#axiomsClean sigmoid_values

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward

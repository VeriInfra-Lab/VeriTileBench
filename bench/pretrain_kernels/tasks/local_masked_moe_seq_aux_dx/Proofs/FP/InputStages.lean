import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SigmoidStage

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def castSource (rows : Nat) (destination : RegionName) : ComputeKernel :=
  let input : RegionName := "input0"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = tl.load($(input) + ((((r2_z / $(16)) % $(32)) * $(16)) + (r2_z % $(16))), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(destination) + r2_z, r2_value)
  }

theorem original_cast_source :
    original2.surfaceBody = (castSource 512 "vto_copy").surfaceBody := rfl

theorem candidate_cast_source :
    candidate2.surfaceBody = (castSource 512 "candidate_vto_copy").surfaceBody := rfl

def castRun (rest : Algebra Word) (rows : Nat) (destination : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (castSource rows destination).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [castSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem cast_run_safe (rest : Algebra Word) (rows : Nat) (destination : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds "input0")
    (outputBound : rows ≤ bounds destination) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (castSource rows destination).surfaceBody s := by
  simp [castSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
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

theorem cast_frame (rest : Algebra Word) (rows : Nat) (destination : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ destination ∨ rows ≤ off) :
    (castRun rest rows destination s).val.mem r off = s.mem r off := by
  simp only [castRun]
  exact DenseRoundtrip.dense_frame rows destination _ _ r off outside

theorem cast_values (rest : Algebra Word) (rows : Nat) (destination : RegionName) (s : State Word)
    (fit : rows ≤ 512)
    (raw : ∀ i < 512, s.mem "input0" i = Cell.mk .bf16 (store16 (logitsWord i)))
    (i : Nat) (inside : i < rows) :
    (castRun rest rows destination s).val.mem destination i =
      Cell.mk .real (store32 (FP.cast .fp32 .ieeeValue (logitsWord i))) := by
  simp only [castRun]
  rw [PointwiseScratch.dense_at rows destination _ _ i inside]
  dsimp only
  have index : i / 16 % 32 * 16 + i % 16 = i := by
    rw [Nat.mod_eq_of_lt (show i / 16 < 32 by omega)]
    omega
  rw [index, raw i (inside.trans_le fit)]
  rfl

theorem input_stages (rest : Algebra Word) (bounds : RegionName → Nat) (widened sigmoid : RegionName)
    (inputBound : 512 ≤ bounds "input0")
    (copyBound : 512 ≤ bounds widened) (sigmoidBound : 512 ≤ bounds sigmoid) (s : State Word)
    (raw : ∀ i < 512, s.mem "input0" i = Cell.mk .bf16 (store16 (logitsWord i))) :
    let statements := (castSource 512 widened).surfaceBody ++
      (sigmoidSource 512 widened sigmoid).surfaceBody
    ∃ t, run (model rest) statements s = some t ∧
      Safety.traceSafeList (model rest) bounds statements s ∧
      (∀ i < 512, t.mem sigmoid i = Cell.mk .real (store32 (witnessSigmoid i))) ∧
      (∀ (region : RegionName) off, (region ≠ widened ∨ 512 ≤ off) →
        (region ≠ sigmoid ∨ 512 ≤ off) → t.mem region off = s.mem region off) := by
  let copy := castRun rest 512 widened s
  let final := sigmoidRun (arithmeticModel rest) 512 widened sigmoid copy.val
  have values := cast_values rest 512 widened s (Nat.le_refl _) raw
  refine ⟨final.val, ?_, ?_, ?_, ?_⟩
  · rw [run_append]
    exact (congrArg (fun result =>
      result.bind (run (model rest) (sigmoidSource 512 widened sigmoid).surfaceBody))
      copy.property).trans final.property
  · rw [Safety.traceSafeList_append]
    refine ⟨cast_run_safe rest 512 widened bounds inputBound copyBound s, ?_⟩
    intro next ran
    have same : next = copy.val := Option.some.inj (ran.symm.trans copy.property)
    subst next
    exact sigmoid_run_safe (arithmeticModel rest) 512 widened sigmoid bounds copyBound sigmoidBound copy.val
  · exact sigmoid_values (arithmeticModel rest) 512 widened sigmoid copy.val (Nat.le_refl _)
      (load_fp32 rest) (cast_real_identity rest) values
  · intro region off outsideCopy outsideSigmoid
    exact (sigmoid_frame (arithmeticModel rest) 512 widened sigmoid copy.val region off outsideSigmoid).trans
      (cast_frame rest 512 widened s region off outsideCopy)

#axiomsClean original_cast_source
#axiomsClean candidate_cast_source
#axiomsClean input_stages

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward

import VeriTile.Triton.Float.WordBackendRules
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.ChunkPlan
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.Witness
import bench.examples.StableLogSumExp.Proofs.UnconditionalModel

namespace VeriTile.Bench.BugDetection.ben_chunked_reduction.WordWitness
open VeriTile Triton FP.Structural FP.Equational FP.Guarded
open _root_.VeriTile.Triton.FP.ChunkedReduction (variance reciprocal witnessBounds)
open rmsnorm_w_fp16_roundtrip.SourceGraph (width32 eps32 square invRMS)
noncomputable section

abbrev Number := FP.Value .fp32

/-- Residual primitives of the two RMS launches. At zero input rsqrt receives
the rounded epsilon. The other three rsqrt words come from the task backends. -/
def rest : Algebra Number :=
  let base := Examples.StableLogSumExpUnconditional.Model.rest
  {base with
    literal := fun p d x =>
      if x = 2048 then width32
      else if x = (0.000001 : ℝ) then eps32
      else base.literal p d x
    unary := fun p op x => match op with
      | .rsqrt =>
        if x = variance Bool.false then reciprocal Bool.false
        else if x = variance Bool.true then reciprocal Bool.true
        else if x = square then invRMS
        else if x = eps32 then FP.Value.ofBits .fp32 0x447a0000
        else base.unary p .rsqrt x
      | _ => base.unary p op x }

/-- The rounded epsilon and the two midpoints around FP32 1000 certify
the residual rsqrt on the all-zero launch. -/
theorem epsilon_rsqrt_rounding :
    eps32.toRat? = some (8796093 / 8796093022208) ∧
    (FP.Value.ofBits .fp32 0x4479ffff).toRat? = some (1000 - 1/16384) ∧
    (FP.Value.ofBits .fp32 0x447a0000).toRat? = some 1000 ∧
    (FP.Value.ofBits .fp32 0x447a0001).toRat? = some (1000 + 1/16384) ∧
    let v : ℝ := 8796093 / 8796093022208
    1000 - 1/32768 < 1 / Real.sqrt v ∧ 1 / Real.sqrt v < 1000 + 1/32768 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply FP.ChunkedReduction.sqrt_midpoints <;> norm_num

abbrev backend := FP.Software.mixedFP32 rest
abbrev domain := FP.Software.UnitOperands.domain

/-- The memory tags agree with the launch. A BF16 cell stores its widened word. -/
def initial : State Number := {wordBase backend with
  mem := fun r _ => if r = "weight" then .mk .real (FP.Value.zero .fp32)
    else .mk .bf16 (FP.CastExact.widenBits (FP.Value.zero .bf16))}

def vals : (IO.FP.io Number).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => FP.CastExact.widenBits (FP.Value.zero .bf16)
  · exact fun _ => FP.Value.zero .fp32

private theorem square_zero (r : Fin 16) (j : Fin 2048) :
    ChunkPlan.squares backend initial r j = FP.Value.zero .fp32 := by
  let z := FP.CastExact.widenBits (FP.Value.zero .bf16)
  change FP.ScalarArithmetic.mul backend (backend.cast (some .fp32) .bf16 .real z)
    (backend.cast (some .fp32) .bf16 .real z) = _
  dsimp only [z]
  rw [FP.Software.mixedFP32_cast_widen_real]
  change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16))
    (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16)) = FP.Value.zero .fp32
  decide +kernel

private theorem tree_zero (r : Fin 16) (t : ReductionTree 2048) :
    FP.ScalarReduction.value backend (ChunkPlan.squares backend initial r)
      (FP.ScalarArithmetic.zero backend) t = FP.Value.zero .fp32 := by
  induction t with
  | input j => exact square_zero r j
  | zero =>
    change backend.literal (some .fp32) .real 0 = _
    simp [backend, FP.Software.mixedFP32, FP.Software.strictFP32,
      FP.Software.scalarFP32, FP.Software.fp32Context]
  | add a b ha hb =>
    rw [FP.ScalarReduction.value, ha, hb]
    change FP.add .ieeeValue (FP.Value.zero .fp32) (FP.Value.zero .fp32) = _
    decide +kernel

private theorem input_bounds : (IO.FP.io Number).InBounds witnessBounds vals := by
  obtain ⟨outside, reads, writes, scratch⟩ := FP.ChunkedReduction.witness_in_bounds
  refine ⟨outside, ?_, ?_, ?_⟩
  · intro i j _
    fin_cases i
    · exact reads (0 : Fin 2) j trivial
    · exact reads (1 : Fin 2) j trivial
  · intro i j _
    fin_cases i
    exact writes (0 : Fin 1) j trivial
  · intro i
    fin_cases i

/-- A faithful IEEE word backend satisfies the complete admitted rule table.
The same all-zero input satisfies the task contracts for every reduction plan. -/
theorem nonvacuity (R : FP.ScalarArithmetic.Rules) (plans : Schedules) :
    FP.Guarded.Models R.assumptions backend domain ∧ FaithfulWords backend ∧
    IO.FP.admissible vals ∧ (IO.FP.io Number).InBounds witnessBounds vals ∧
    (IO.FP.io Number).InputCells vals initial ∧ ChunkPlan.FiniteOperands backend domain plans initial := by
  refine ⟨FP.Software.UnitOperands.mixed_models rest R, FP.Software.mixedFP32_faithful rest,
    trivial, input_bounds, ?_, ?_⟩
  · intro i j _
    fin_cases i <;> rfl
  · intro r t _
    exact ⟨Bool.false, tree_zero r t⟩

#axiomsClean epsilon_rsqrt_rounding
#axiomsClean nonvacuity
end
end VeriTile.Bench.BugDetection.ben_chunked_reduction.WordWitness

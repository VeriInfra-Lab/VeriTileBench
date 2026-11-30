import bench.bug_detection.tasks.rmsnorm_layernorm_swap.Proofs.FP.Source
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Model

namespace VeriTile.Bench.BugDetection.rmsnorm_layernorm_swap.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (zero16 zero32)
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000

def centeredReciprocal : FP.Value .fp32 := FP.Value.ofBits .fp32 0x447a0000
def meanSum : FP.Value .fp32 := FP.Value.ofBits .fp32 0x48800000

def epsRat : Rat := 8796093 / 8796093022208
def lowerMidpoint : Rat := 1000 - 1/32768
def upperMidpoint : Rat := 1000 + 1/32768

theorem epsilon_rational : eps32.toRat? = some epsRat := by decide +kernel

theorem midpoint_products :
    lowerMidpoint^2 * epsRat < 1 ∧ 1 < upperMidpoint^2 * epsRat := by decide +kernel

/-- The exact reciprocal square root at the observed rounded epsilon lies
inside the rounding interval of the FP32 word for 1000. -/
theorem reciprocal_midpoints :
    (lowerMidpoint : ℝ) < 1 / Real.sqrt (epsRat : ℝ) ∧
      1 / Real.sqrt (epsRat : ℝ) < (upperMidpoint : ℝ) := by
  have epsPositive : (0 : ℝ) < (epsRat : ℝ) := by exact_mod_cast (by decide +kernel : (0 : Rat) < epsRat)
  have lowPositive : (0 : ℝ) ≤ (lowerMidpoint : ℝ) := by
    exact_mod_cast (by decide +kernel : (0 : Rat) ≤ lowerMidpoint)
  have highPositive : (0 : ℝ) ≤ (upperMidpoint : ℝ) := by
    exact_mod_cast (by decide +kernel : (0 : Rat) ≤ upperMidpoint)
  have sqrtPositive := Real.sqrt_pos.2 epsPositive
  have lowSquared : ((lowerMidpoint : ℝ) * Real.sqrt (epsRat : ℝ))^2 < 1 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt epsPositive)]
    exact_mod_cast midpoint_products.1
  have highSquared : (1 : ℝ) < ((upperMidpoint : ℝ) * Real.sqrt (epsRat : ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt epsPositive)]
    exact_mod_cast midpoint_products.2
  have low := (sq_lt_sq₀ (mul_nonneg lowPositive (le_of_lt sqrtPositive)) (by norm_num : (0 : ℝ) ≤ 1)).mp
    (by simpa using lowSquared)
  have high := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg highPositive (le_of_lt sqrtPositive))).mp
    (by simpa using highSquared)
  exact ⟨(lt_div_iff₀ sqrtPositive).2 low, (div_lt_iff₀ sqrtPositive).2 high⟩

def baseRest (rest : Algebra Carrier) : Algebra Carrier :=
  {rest with unary := fun p op a =>
    match op with
    | .rsqrt => if a.2 = eps32 then value32 centeredReciprocal else rest.unary p op a
    | _ => rest.unary p op a}

def model (rest : Algebra Carrier) : Algebra Carrier := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model (baseRest rest)

theorem epsilon_rsqrt (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .rsqrt (value32 eps32) = value32 centeredReciprocal := by
  have distinct : eps32 ≠ square := by decide +kernel
  have projection : (value32 eps32).2 = eps32 := rfl
  change (if (value32 eps32).2 = square then value32 invRMS
    else if (value32 eps32).2 = eps32 then value32 centeredReciprocal
    else rest.unary (some .fp32) .rsqrt (value32 eps32)) = _
  simp only [projection, distinct, ↓reduceIte]

theorem mean_sum :
    (List.finRange 2048).foldl (fun acc _ => FP.add .ieeeValue acc x32) zero32 = meanSum := by
  let step := (fun carry (col : Nat) => FP.add .ieeeValue carry (x32))
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val 2048 step zero32]
  change (List.range' 0 2048).foldl step zero32 = meanSum
  have prefix256 : (List.range' 0 256).foldl step zero32 = (FP.Value.ofBits .fp32 0x47000000) := by
    decide +kernel
  have prefix512 : (List.range' 0 512).foldl step zero32 = (FP.Value.ofBits .fp32 0x47800000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 256 256, prefix256]
    change (List.range' 256 256).foldl step (FP.Value.ofBits .fp32 0x47000000) = (FP.Value.ofBits .fp32 0x47800000)
    decide +kernel
  have prefix768 : (List.range' 0 768).foldl step zero32 = (FP.Value.ofBits .fp32 0x47c00000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 512 256, prefix512]
    change (List.range' 512 256).foldl step (FP.Value.ofBits .fp32 0x47800000) = (FP.Value.ofBits .fp32 0x47c00000)
    decide +kernel
  have prefix1024 : (List.range' 0 1024).foldl step zero32 = (FP.Value.ofBits .fp32 0x48000000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 768 256, prefix768]
    change (List.range' 768 256).foldl step (FP.Value.ofBits .fp32 0x47c00000) = (FP.Value.ofBits .fp32 0x48000000)
    decide +kernel
  have prefix1280 : (List.range' 0 1280).foldl step zero32 = (FP.Value.ofBits .fp32 0x48200000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1024 256, prefix1024]
    change (List.range' 1024 256).foldl step (FP.Value.ofBits .fp32 0x48000000) = (FP.Value.ofBits .fp32 0x48200000)
    decide +kernel
  have prefix1536 : (List.range' 0 1536).foldl step zero32 = (FP.Value.ofBits .fp32 0x48400000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1280 256, prefix1280]
    change (List.range' 1280 256).foldl step (FP.Value.ofBits .fp32 0x48200000) = (FP.Value.ofBits .fp32 0x48400000)
    decide +kernel
  have prefix1792 : (List.range' 0 1792).foldl step zero32 = (FP.Value.ofBits .fp32 0x48600000) := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1536 256, prefix1536]
    change (List.range' 1536 256).foldl step (FP.Value.ofBits .fp32 0x48400000) = (FP.Value.ofBits .fp32 0x48600000)
    decide +kernel
  have prefix2048 : (List.range' 0 2048).foldl step zero32 = meanSum := by
    rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append 0 1792 256, prefix1792]
    change (List.range' 1792 256).foldl step (FP.Value.ofBits .fp32 0x48600000) = meanSum
    decide +kernel
  exact prefix2048

theorem mean_divide : FP.div .ieeeValue meanSum width32 = x32 := by decide +kernel
theorem center_sub : FP.sub .ieeeValue x32 x32 = zero32 := by decide +kernel
theorem zero_mul_zero : FP.mul .ieeeValue zero32 zero32 = zero32 := by decide +kernel
theorem zero_div_width : FP.div .ieeeValue zero32 width32 = zero32 := by decide +kernel
theorem zero_add_epsilon : FP.add .ieeeValue zero32 eps32 = eps32 := by decide +kernel
theorem centered_zero : FP.mul .ieeeValue zero32 centeredReciprocal = zero32 := by decide +kernel
theorem weight_mul_zero : FP.mul .ieeeValue weight32 zero32 = zero32 := by decide +kernel
theorem cast_zero : FP.cast .bf16 .ieeeValue zero32 = zero16 := by decide +kernel

#axiomsClean epsilon_rational
#axiomsClean midpoint_products
#axiomsClean reciprocal_midpoints
#axiomsClean epsilon_rsqrt
#axiomsClean mean_sum
#axiomsClean mean_divide
#axiomsClean center_sub
#axiomsClean zero_mul_zero
#axiomsClean zero_div_width
#axiomsClean zero_add_epsilon
#axiomsClean centered_zero
#axiomsClean weight_mul_zero
#axiomsClean cast_zero
end
end VeriTile.Bench.BugDetection.rmsnorm_layernorm_swap.SourceGraph

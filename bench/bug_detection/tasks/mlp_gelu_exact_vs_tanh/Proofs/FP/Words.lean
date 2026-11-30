import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Tail
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 5200000

abbrev gateWord := FP.Value.ofBits .bf16 0xc0b0
abbrev half16 := FP.Value.ofBits .bf16 0x3f00
abbrev linearCoeff := FP.round .bf16 .ieeeValue (3989422804014327/5000000000000000)
abbrev cubicCoeff := FP.round .bf16 .ieeeValue (8943/200000)
abbrev erfCoeff := FP.round .bf16 .ieeeValue (1767766952966369/2500000000000000)
abbrev tanhArg := FP.Value.ofBits .fp32 0xc1250000
abbrev erfArg := FP.Value.ofBits .fp32 0xc0790000
abbrev tanhValue := FP.Value.ofBits .fp32 0xbf800000
abbrev erfValue := FP.Value.ofBits .fp32 0xbf7fffff
abbrev candidateValue := FP.Value.ofBits .bf16 0xb430

def tanhArgument (g : FP.Value .bf16) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (FP.mul .ieeeValue linearCoeff (FP.add .ieeeValue g
    (FP.mul .ieeeValue (FP.mul .ieeeValue (FP.mul .ieeeValue cubicCoeff g) g) g)))

def erfArgument (g : FP.Value .bf16) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (FP.mul .ieeeValue g erfCoeff)

theorem tanh_argument : tanhArgument gateWord=tanhArg := by decide +kernel
theorem erf_argument : erfArgument gateWord=erfArg := by decide +kernel
theorem tanh_argument_rat : tanhArg.toRat?=some (-165/16) := by decide +kernel
theorem erf_argument_rat : erfArg.toRat?=some (-249/64) := by decide +kernel
theorem tanh_zero_arg : tanhArgument zero16=zero32 := by decide +kernel
theorem erf_zero_arg : erfArgument zero16=zero32 := by decide +kernel

theorem tanh_selected_interval :
    -1-1/16777216 < Real.tanh (-165/16) ∧ Real.tanh (-165/16)< -1+1/33554432 :=
  tanh_rounding_interval _ (by norm_num)

theorem erf_selected_interval :
    -1+1/33554432 < VeriTile.Math.realErf (-249/64) ∧ VeriTile.Math.realErf (-249/64)< -1+3/33554432 := by
  have h := erf_rounding_interval (249/64) (by norm_num) (by norm_num)
  convert h using 3 <;> ring

theorem erf_at_zero : VeriTile.Math.realErf 0=0 := by simp [VeriTile.Math.realErf]

/-- The nonlinearity result is multiplied by the source's BF16-rounded half
of the gate, using the precisions retained in the checked-in Lean AST. -/
def afterGelu (g : FP.Value .bf16) (unary : FP.Value .fp32) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue (FP.mul .ieeeValue half16 g)) (FP.add .ieeeValue one32 unary))

theorem original_zeroes :
    afterGelu gateWord tanhValue=FP.Value.ofBits .bf16 0x8000 ∧
      afterGelu zero16 zero32=zero16 := by decide +kernel

theorem candidate_word : afterGelu gateWord erfValue=candidateValue := by decide +kernel

theorem output_words_differ : zero16≠candidateValue := by decide +kernel

#axiomsClean erf_selected_interval
#axiomsClean tanh_selected_interval
#axiomsClean output_words_differ
end
end VeriTile.Triton.FP.GeluComparison

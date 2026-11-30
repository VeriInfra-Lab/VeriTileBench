import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Source

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (p32 tiny16 big16 two16 half32 half16 weight16 exact_sigmoid_from_one)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5200000

abbrev selectedWeight := weight16 Bool.false
abbrev gateWord := FP.Value.ofBits .bf16 0x2ff1
abbrev gateWide := FP.Value.ofBits .fp32 0x2ff10000
abbrev upWord := FP.Value.ofBits .bf16 0x4df1
abbrev activatedWord := FP.Value.ofBits .bf16 0x3de3
abbrev candidateWord := FP.Value.ofBits .bf16 0x3e63

theorem weight_gate : FP.mul .ieeeValue selectedWeight tiny16=gateWord := by decide +kernel
theorem weight_up : FP.mul .ieeeValue selectedWeight big16=upWord := by decide +kernel
theorem gate_cast : FP.cast .fp32 .ieeeValue gateWord=gateWide := by decide +kernel
theorem gate_exponent_rat : gateWide.toRat?=some (241/549755813888) := by decide +kernel

/-- The rounded exponential in sigmoid is one for the smaller positive
gate reached after scaling the input. -/
theorem rounded_exp_gate :
    (1-1/33554432:ℝ)<Real.exp (-241/549755813888) ∧
      Real.exp (-241/549755813888)<1+1/16777216 := by
  constructor
  · calc
      (1-1/33554432:ℝ)<(-241/549755813888)+1 := by norm_num
      _≤Real.exp (-241/549755813888) := Real.add_one_le_exp _
  · have bound : Real.exp (-241/549755813888)<Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at bound
    linarith

theorem different : selectedWeight≠candidateWord := by decide +kernel

def extra (rest : Algebra Carrier) : Algebra Carrier :=
  {rest with unary := fun p op x=>
    match op with
    | .sigmoid =>
        if x.2=gateWide then value32 (FP.div .ieeeValue one32 (FP.add .ieeeValue one32 one32))
        else rest.unary p op x
    | _ => rest.unary p op x}

abbrev profile (rest : Algebra Carrier) := MoETopKRenorm.profile (extra rest)

theorem sigmoid_gate (rest : Algebra Carrier) :
    (profile rest).unary p32 .sigmoid (value32 gateWide)=value32 half32 := by
  have nonzero : gateWide≠zero32 ∧ gateWide≠MoETopKRenorm.tiny32 := by decide +kernel
  have outer : ¬(gateWide=zero32 ∨ gateWide=MoETopKRenorm.tiny32) := by tauto
  change (if gateWide=zero32 ∨ gateWide=MoETopKRenorm.tiny32 then
      value32 (FP.div .ieeeValue one32 (FP.add .ieeeValue one32 one32))
    else (OnlineSoftmax.profile (extra rest)).unary p32 .sigmoid (value32 gateWide))=_
  rw [if_neg outer]
  change (if gateWide=gateWide then value32 (FP.div .ieeeValue one32 (FP.add .ieeeValue one32 one32))
    else rest.unary p32 .sigmoid (value32 gateWide))=_
  rw [if_pos rfl,exact_sigmoid_from_one]

#axiomsClean rounded_exp_gate
#axiomsClean sigmoid_gate
#axiomsClean different
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput

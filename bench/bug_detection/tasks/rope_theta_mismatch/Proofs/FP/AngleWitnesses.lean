import bench.bug_detection.tasks.rope_theta_mismatch.Proofs.FP.AngleWords

namespace VeriTile.Triton.FP.RotaryAngle
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RotaryPair (Carrier bfZero bfOne sample inputAt input_sample sfLiteral)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

def singleNonzero (offset off : Nat) : FP.Value .bf16 := if off=offset then bfOne else bfZero

theorem thetaLeft_phase (rest : Algebra Carrier) :
    phase (model rest) .reference 16 1 32 = .sf thetaLeftPhase := by
  have frequencyValue : frequency (model rest) .reference 32 = .sf frequency100 := freq32_reference rest .reference (Or.inl rfl)
  have rounded : FP.mul .ieeeValue (sfLiteral 1) frequency100 = thetaLeftPhase := by decide +kernel
  simp only [phase,show 1%16=1 by decide,from_nat,cast_real,frequencyValue,multiply,
    cast_half,widen_half,rounded]

theorem thetaLeft_result (rest : Algebra Carrier) :
    scalarResult (model rest) .reference 16 (sample (singleNonzero 224)) 1 32 =
      .bf (FP.Value.ofBits .bf16 0xbc24) := by
  apply scalar_from_words rest .reference (sample (singleNonzero 224)) 16 1 32
    thetaLeftPhase thetaLeftCos thetaLeftSin bfZero bfOne
    (FP.Value.ofBits .bf16 0xbc24) (by decide) (thetaLeft_phase rest)
  · decide +kernel
  · simp only [input_sample,singleNonzero]
    rfl
  · simp only [input_sample,singleNonzero]
    rfl
  · decide +kernel

#axiomsClean thetaLeft_phase
#axiomsClean thetaLeft_result

theorem thetaRight_phase (rest : Algebra Carrier) :
    phase (model rest) .newTheta 16 1 32 = .sf thetaRightPhase := by
  have frequencyValue : frequency (model rest) .newTheta 32 = .sf frequency1000 := freq32_million rest
  have rounded : FP.mul .ieeeValue (sfLiteral 1) frequency1000 = thetaRightPhase := by decide +kernel
  simp only [phase,show 1%16=1 by decide,from_nat,cast_real,frequencyValue,multiply,
    cast_half,widen_half,rounded]

theorem thetaRight_result (rest : Algebra Carrier) :
    scalarResult (model rest) .newTheta 16 (sample (singleNonzero 224)) 1 32 =
      .bf (FP.Value.ofBits .bf16 0xba83) := by
  apply scalar_from_words rest .newTheta (sample (singleNonzero 224)) 16 1 32
    thetaRightPhase thetaRightCos thetaRightSin bfZero bfOne
    (FP.Value.ofBits .bf16 0xba83) (by decide) (thetaRight_phase rest)
  · decide +kernel
  · simp only [input_sample,singleNonzero]
    rfl
  · simp only [input_sample,singleNonzero]
    rfl
  · decide +kernel

#axiomsClean thetaRight_phase
#axiomsClean thetaRight_result

theorem frequencyLeft_phase (rest : Algebra Carrier) :
    phase (model rest) .reference 64 10 32 = .sf frequencyLeftPhase := by
  have frequencyValue : frequency (model rest) .reference 32 = .sf frequency100 := freq32_reference rest .reference (Or.inl rfl)
  have rounded : FP.mul .ieeeValue (sfLiteral 10) frequency100 = frequencyLeftPhase := by decide +kernel
  simp only [phase,show 10%64=10 by decide,from_nat,cast_real,frequencyValue,multiply,
    cast_half,widen_half,rounded]

theorem frequencyLeft_result (rest : Algebra Carrier) :
    scalarResult (model rest) .reference 64 (sample (singleNonzero 1376)) 10 32 =
      .bf (FP.Value.ofBits .bf16 0xbdcc) := by
  apply scalar_from_words rest .reference (sample (singleNonzero 1376)) 64 10 32
    frequencyLeftPhase frequencyLeftCos frequencyLeftSin bfZero bfOne
    (FP.Value.ofBits .bf16 0xbdcc) (by decide) (frequencyLeft_phase rest)
  · decide +kernel
  · simp only [input_sample,singleNonzero]
    rfl
  · simp only [input_sample,singleNonzero]
    rfl
  · decide +kernel

#axiomsClean frequencyLeft_phase
#axiomsClean frequencyLeft_result

theorem frequencyRight_phase (rest : Algebra Carrier) :
    phase (model rest) .narrowFrequency 64 10 32 = .sf frequencyRightPhase := by
  have frequencyValue : frequency (model rest) .narrowFrequency 32 = .sf (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue frequency100)) := freq32_reference rest .narrowFrequency (Or.inr rfl)
  have rounded : FP.mul .ieeeValue (sfLiteral 10) (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue frequency100)) = frequencyRightPhase := by decide +kernel
  simp only [phase,show 10%64=10 by decide,from_nat,cast_real,frequencyValue,multiply,
    cast_half,widen_half,rounded]

theorem frequencyRight_result (rest : Algebra Carrier) :
    scalarResult (model rest) .narrowFrequency 64 (sample (singleNonzero 1376)) 10 32 =
      .bf (FP.Value.ofBits .bf16 0xbdcd) := by
  apply scalar_from_words rest .narrowFrequency (sample (singleNonzero 1376)) 64 10 32
    frequencyRightPhase frequencyRightCos frequencyRightSin bfZero bfOne
    (FP.Value.ofBits .bf16 0xbdcd) (by decide) (frequencyRight_phase rest)
  · decide +kernel
  · simp only [input_sample,singleNonzero]
    rfl
  · simp only [input_sample,singleNonzero]
    rfl
  · decide +kernel

#axiomsClean frequencyRight_phase
#axiomsClean frequencyRight_result

theorem angleLeft_phase (rest : Algebra Carrier) :
    phase (model rest) .reference 64 12 16 = .sf angleLeftPhase := by
  have frequencyValue : frequency (model rest) .reference 16 = .sf frequency10 := freq16 rest .reference (Or.inl rfl)
  have rounded : FP.mul .ieeeValue (sfLiteral 12) frequency10 = angleLeftPhase := by decide +kernel
  simp only [phase,show 12%64=12 by decide,from_nat,cast_real,frequencyValue,multiply,
    cast_half,widen_half,rounded]

theorem angleLeft_result (rest : Algebra Carrier) :
    scalarResult (model rest) .reference 64 (sample (singleNonzero 1552)) 12 16 =
      .bf (FP.Value.ofBits .bf16 0x3eba) := by
  apply scalar_from_words rest .reference (sample (singleNonzero 1552)) 64 12 16
    angleLeftPhase angleLeftCos angleLeftSin bfOne bfZero
    (FP.Value.ofBits .bf16 0x3eba) (by decide) (angleLeft_phase rest)
  · decide +kernel
  · simp only [input_sample,singleNonzero]
    rfl
  · simp only [input_sample,singleNonzero]
    rfl
  · decide +kernel

#axiomsClean angleLeft_phase
#axiomsClean angleLeft_result

theorem angleRight_phase (rest : Algebra Carrier) :
    phase (model rest) .halfAngle 64 12 16 = .sf angleRightPhase := by
  have frequencyValue : frequency (model rest) .halfAngle 16 = .sf frequency10 := freq16 rest .halfAngle (Or.inr rfl)
  have rounded : VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph.asHalf (FP.mul .ieeeValue (sfLiteral 12) frequency10) = angleRightPhase := by decide +kernel
  simp only [phase,show 12%64=12 by decide,from_nat,cast_real,frequencyValue,multiply,
    cast_half,widen_half,rounded]

theorem angleRight_result (rest : Algebra Carrier) :
    scalarResult (model rest) .halfAngle 64 (sample (singleNonzero 1552)) 12 16 =
      .bf (FP.Value.ofBits .bf16 0x3eb9) := by
  apply scalar_from_words rest .halfAngle (sample (singleNonzero 1552)) 64 12 16
    angleRightPhase angleRightCos angleRightSin bfOne bfZero
    (FP.Value.ofBits .bf16 0x3eb9) (by decide) (angleRight_phase rest)
  · decide +kernel
  · simp only [input_sample,singleNonzero]
    rfl
  · simp only [input_sample,singleNonzero]
    rfl
  · decide +kernel

#axiomsClean angleRight_phase
#axiomsClean angleRight_result

end
end VeriTile.Triton.FP.RotaryAngle

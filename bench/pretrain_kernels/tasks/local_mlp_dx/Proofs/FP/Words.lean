import bench.bug_detection.tasks.attention__sq16.Proofs.FP.Words

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def gateParameter : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4616
def upParameter : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4296
def upstreamParameter : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4248
def gateNext : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4244
def upNext : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3ec1

def weightScale : FP.Value .fp32 := FP.round .fp32 .ieeeValue (1/50 : Rat)
def calibratedScale : FP.Value .bf16 := FP.cast .bf16 .ieeeValue weightScale

def weigh (x : FP.Value .bf16) : FP.Value .bf16 := FP.mul .ieeeValue x calibratedScale

def positiveGate : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4340
def positiveUp : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3fc0
def positiveDY : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3f80

theorem weights :
    weigh gateParameter=positiveGate ∧ weigh upParameter=positiveUp ∧
      weigh upstreamParameter=positiveDY ∧ weigh zero16=zero16 := by decide +kernel

def positiveGate32 : FP.Value .fp32 := FP.cast .fp32 .ieeeValue positiveGate
def negativeGate32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0xc3400000
def half : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f000000

theorem exponential_interval :
    negativeGate32.toRat? = some (-192) ∧ 0<Real.exp (-192) ∧ Real.exp (-192) < 1/(2:ℝ)^150 :=
  ⟨by decide +kernel, VeriTile.Triton.FP.FiniteMaskAttention.underflow (-192) (by norm_num)⟩

def sampledSigmoid (rest : Algebra Carrier) (p : Option ComputeDType) (x : Carrier) : Carrier :=
  if x.2=positiveGate32 then value32 (FP.div .ieeeValue one32 (FP.add .ieeeValue one32 zero32))
  else if x.2=zero32 then value32 (FP.div .ieeeValue one32 (FP.add .ieeeValue one32 one32))
  else rest.unary p .sigmoid x

def witnessRest (rest : Algebra Carrier) : Algebra Carrier :=
  {rest with
    literal := fun p d x=>if x=(0.02 : ℝ) then value32 weightScale else rest.literal p d x
    unary := fun p op x=>match op with
      | .sigmoid => sampledSigmoid rest p x
      | _ => rest.unary p op x}

theorem saturated_word : FP.div .ieeeValue one32 (FP.add .ieeeValue one32 zero32)=one32 := by decide +kernel

def widen (x : FP.Value .bf16) := FP.cast .fp32 .ieeeValue x

def gateGradient (gate up dy sigmoid : FP.Value .fp32) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue
    (FP.mul .ieeeValue (FP.mul .ieeeValue (FP.mul .ieeeValue dy up) sigmoid)
      (FP.add .ieeeValue one32 (FP.mul .ieeeValue gate (FP.sub .ieeeValue one32 sigmoid))))

def upGradient (gate dy sigmoid : FP.Value .fp32) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue dy (FP.mul .ieeeValue gate sigmoid))

theorem active_gradients :
    gateGradient (widen positiveGate) (widen positiveUp) (widen positiveDY) one32=positiveUp ∧
      upGradient (widen positiveGate) (widen positiveDY) one32=positiveGate := by decide +kernel

theorem silent_gradients :
    gateGradient zero32 zero32 zero32 half=zero16 ∧ upGradient zero32 zero32 half=zero16 := by decide +kernel

def gateTerm : FP.Value .fp32 := FP.mul .ieeeValue (widen positiveUp) (widen (weigh gateNext))
def upTerm : FP.Value .fp32 := FP.mul .ieeeValue (widen positiveGate) (widen (weigh upNext))
def oldWord : FP.Value .bf16 := FP.add .ieeeValue (FP.cast .bf16 .ieeeValue upTerm) (FP.cast .bf16 .ieeeValue gateTerm)
def newWord : FP.Value .bf16 := FP.cast .bf16 .ieeeValue (FP.add .ieeeValue gateTerm upTerm)

theorem different : oldWord=FP.Value.ofBits .bf16 0x403a ∧ newWord=FP.Value.ofBits .bf16 0x403b ∧
    oldWord ≠ newWord := by decide +kernel

#axiomsClean weights
#axiomsClean exponential_interval
#axiomsClean active_gradients
#axiomsClean silent_gradients
#axiomsClean different
end
end VeriTile.Triton.FP.MLPBackwardDX

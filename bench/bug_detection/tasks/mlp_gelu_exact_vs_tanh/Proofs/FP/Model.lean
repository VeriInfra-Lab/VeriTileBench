import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Words
import bench.bug_detection.tasks.ben_online_softmax.Proofs.FP.Model
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Profile

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6700000

abbrev p32 : Option ComputeDType := some .fp32

/-- The IEEE algebra at all scalar operands reached by the witness. The two
transcendental words at the negative arguments have certified rounding intervals. -/
def profile (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Triton.FP.OnlineSoftmax.profile rest
  {base with
    literal := fun p d x=>
      if x=0.5 ∧ d=.bf16 then value16 half16
      else if x=0.7978845608028654 ∧ d=.bf16 then value16 linearCoeff
      else if x=0.044715 ∧ d=.bf16 then value16 cubicCoeff
      else if x=0.7071067811865476 ∧ d=.bf16 then value16 erfCoeff
      else if x=1 ∧ d=.real then value32 one32
      else base.literal p d x
    unary := fun p op a=>
      match op with
      | .tanh =>
          if a.2=tanhArg then value32 tanhValue
          else if a.2=zero32 then value32 zero32 else base.unary p op a
      | .erf =>
          if a.2=erfArg then value32 erfValue
          else if a.2=zero32 then value32 zero32 else base.unary p op a
      | _ => base.unary p op a }

theorem supports (rest : Algebra Carrier) : Generic.DotSupport (profile rest) (dot16 rest) := by
  intro p m k n a b
  exact dot_supported rest p a b

def projected (M : Algebra Carrier) (dot : Generic.DotOracle) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) : Values Carrier .bf16 [m,n] :=
  fun i=>M.cast none .fp32 .bf16 (dot a b i)

def sourceArg (M : Algebra Carrier) (candidate : Bool) (g : Carrier) : Carrier :=
  let mul := M.binary p32 .bf16 .mul
  let coeff := M.literal p32 .bf16
  M.cast p32 .bf16 .real
    (if candidate then mul g (coeff 0.7071067811865476)
     else mul (coeff 0.7978845608028654) (M.binary p32 .bf16 .add g (mul (mul (mul (coeff 0.044715) g) g) g)))

def gelu (M : Algebra Carrier) (candidate : Bool) (g : Carrier) : Carrier :=
  let half := M.binary p32 .bf16 .mul (M.literal p32 .bf16 0.5) g
  let a := M.unary p32 (if candidate then .erf else .tanh) (sourceArg M candidate g)
  M.binary none .real .mul (M.cast p32 .bf16 .real half)
    (M.binary p32 .real .add (M.literal p32 .real 1) a)

def gated (M : Algebra Carrier) (candidate : Bool)
    (g u : Values Carrier .bf16 [16,1024]) : Values Carrier .bf16 [16,1024] :=
  fun i=>M.cast none .bf16 .bf16
    (M.binary p32 .bf16 .mul (M.cast none .real .bf16 (gelu M candidate (g i))) (u i))

private theorem literals (rest : Algebra Carrier) :
    (profile rest).literal p32 .bf16 0.5=value16 half16 ∧
    (profile rest).literal p32 .bf16 0.7978845608028654=value16 linearCoeff ∧
    (profile rest).literal p32 .bf16 0.044715=value16 cubicCoeff ∧
    (profile rest).literal p32 .bf16 0.7071067811865476=value16 erfCoeff ∧
    (profile rest).literal p32 .real 1=value32 one32 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold profile <;>
    norm_num [show FloatDType.real≠.bf16 by decide,show FloatDType.bf16≠.real by decide]

theorem argument_word (rest : Algebra Carrier) (candidate : Bool) (g : FP.Value .bf16) :
    sourceArg (profile rest) candidate (value16 g)=
      value32 (if candidate then erfArgument g else tanhArgument g) := by
  obtain ⟨_,ℓ,c,e,_⟩ := literals rest
  have mul (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl
  have add (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .add (value16 a) (value16 b)=value16 (FP.add .ieeeValue a b) := rfl
  have wide (a : FP.Value .bf16) :
      (profile rest).cast p32 .bf16 .real (value16 a)=value32 (FP.cast .fp32 .ieeeValue a) := rfl
  cases candidate <;>
    simp only [sourceArg,ℓ,c,e,mul,add,wide,tanhArgument,erfArgument,Bool.false_eq_true,if_false,if_pos rfl,if_true]

theorem tanh_gate_or_zero (rest : Algebra Carrier) (active : Bool) :
    (profile rest).unary p32 .tanh
      (sourceArg (profile rest) Bool.false (value16 (if active then gateWord else zero16)))=
        value32 (if active then tanhValue else zero32) := by
  have separated : zero32≠tanhArg := by decide +kernel
  cases active
  · simp only [argument_word,Bool.false_eq_true,if_false,tanh_zero_arg]
    change (if zero32=tanhArg then value32 tanhValue else if zero32=zero32 then value32 zero32 else
      (OnlineSoftmax.profile rest).unary p32 .tanh (value32 zero32))=_
    simp only [if_neg separated,if_pos rfl,if_true]
  · simp only [argument_word,Bool.false_eq_true,if_false,if_pos rfl,if_true,tanh_argument]
    change (if tanhArg=tanhArg then value32 tanhValue else if tanhArg=zero32 then value32 zero32 else
      (OnlineSoftmax.profile rest).unary p32 .tanh (value32 tanhArg))=_
    rw [if_pos rfl]

theorem erf_gate_or_zero (rest : Algebra Carrier) (active : Bool) :
    (profile rest).unary p32 .erf
      (sourceArg (profile rest) Bool.true (value16 (if active then gateWord else zero16)))=
        value32 (if active then erfValue else zero32) := by
  have separated : zero32≠erfArg := by decide +kernel
  cases active
  · simp only [argument_word,Bool.false_eq_true,if_false,if_pos rfl,if_true,erf_zero_arg]
    change (if zero32=erfArg then value32 erfValue else if zero32=zero32 then value32 zero32 else
      (OnlineSoftmax.profile rest).unary p32 .erf (value32 zero32))=_
    simp only [if_neg separated,if_pos rfl,if_true]
  · simp only [argument_word,if_pos rfl,if_true,erf_argument]
    change (if erfArg=erfArg then value32 erfValue else if erfArg=zero32 then value32 zero32 else
      (OnlineSoftmax.profile rest).unary p32 .erf (value32 erfArg))=_
    rw [if_pos rfl]

theorem gelu_narrow_word (rest : Algebra Carrier) (candidate : Bool) (g : FP.Value .bf16)
    (nonlin : FP.Value .fp32)
    (known : (profile rest).unary p32 (if candidate then .erf else .tanh)
      (sourceArg (profile rest) candidate (value16 g))=value32 nonlin) :
    (profile rest).cast none .real .bf16 (gelu (profile rest) candidate (value16 g))=value16 (afterGelu g nonlin) := by
  unfold gelu
  obtain ⟨h,_,_,_,one⟩ := literals rest
  have mh (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl
  have wid (a : FP.Value .bf16) :
      (profile rest).cast p32 .bf16 .real (value16 a)=value32 (FP.cast .fp32 .ieeeValue a) := rfl
  have ms (a b : FP.Value .fp32) :
      (profile rest).binary none .real .mul (value32 a) (value32 b)=value32 (FP.mul .ieeeValue a b) := rfl
  have add (a b : FP.Value .fp32) :
      (profile rest).binary p32 .real .add (value32 a) (value32 b)=value32 (FP.add .ieeeValue a b) := rfl
  have nar (a : FP.Value .fp32) :
      (profile rest).cast none .real .bf16 (value32 a)=value16 (FP.cast .bf16 .ieeeValue a) := rfl
  simp only [h,one,known,mh,wid,ms,add,nar,afterGelu]

#axiomsClean supports
#axiomsClean gelu_narrow_word
end
end VeriTile.Triton.FP.GeluComparison

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SelectedWords

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

def causalOff (i : Nat) : Bool :=
  decide (((i/128%128 : Nat) : Int) < ((i%128 : Nat) : Int))

def oldCausalWord (i : Nat) : FP.Value .bf16 :=
  if causalOff i then mask16 else plus16

def newCausalWord (i : Nat) : FP.Value .fp32 :=
  if causalOff i then negativeInfinity else scaledScore

theorem causal_wrap (i : Nat) :
    causalOff (i/128%128*128+i%128)=causalOff i := by
  unfold causalOff
  have a : (i/128%128*128+i%128)/128%128=i/128%128 := by omega
  have b : (i/128%128*128+i%128)%128=i%128 := by omega
  rw [a,b]

theorem inf_mask (i : Nat) :
    FP.add .ieeeValue positiveInf16 (oldCausalWord i)=positiveInf16 := by
  unfold oldCausalWord
  split
  · exact attention_scores.2.2.2.1
  · exact attention_scores.2.2.2.2.1

theorem inf_widen :
    FP.cast .fp32 .ieeeValue positiveInf16=positiveInfinity := by
  decide +kernel

theorem mask_narrow :
    FP.cast .bf16 .ieeeValue mask32=mask16 := rfl

theorem exact_exp_zero : Real.exp (0 : ℝ)=1 := Real.exp_zero

def witnessRest (rest : Algebra Word) : Algebra Word :=
  {rest with unary := fun p op a =>
    match op with
    | .exp => if a.f32=zero32 then store32 one32 else rest.unary p op a
    | _ => rest.unary p op a}

theorem exact_exps (rest : Algebra Word) (p : Option ComputeDType) :
    (model (witnessRest rest)).unary p .exp (store32 zero32)=store32 one32 ∧
    (model (witnessRest rest)).unary p .exp (store32 negativeInfinity)=store32 zero32 ∧
    (model (witnessRest rest)).unary p .exp (store32 nan32)=store32 nan32 := by
  have notNan : zero32.isNaN=Bool.false := by decide +kernel
  have notNeg : zero32≠negativeInfinity := by decide +kernel
  have notPos : zero32≠positiveInfinity := by decide +kernel
  have infNotNan : negativeInfinity.isNaN=Bool.false := by decide +kernel
  have yesNan : nan32.isNaN=Bool.true := by decide +kernel
  have negNotZero : negativeInfinity≠zero32 := by decide +kernel
  have nanNotZero : nan32≠zero32 := by decide +kernel
  simp [model,arithmetic,elementary,FA4MLA.arithmetic,FA4MLA.elementary,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,store32,witnessRest,
    notNan,notNeg,notPos,infNotNan,yesNan,negNotZero,nanNotZero]

#axiomsClean causal_wrap
#axiomsClean inf_mask
#axiomsClean exact_exp_zero
#axiomsClean exact_exps
end
end VeriTile.Triton.FP.NonAbsorbWideScore

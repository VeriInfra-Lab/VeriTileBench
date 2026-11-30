import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph

namespace VeriTile.Triton.FP.FA4NativeNorm
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5400000

def epsilonWord : FP.Value .fp32 := FP.round .fp32 .ieeeValue (1/1000000)

theorem epsilon_same_word :
    FP.round .fp32 .ieeeValue (9999999974752427/10000000000000000000000 : Rat)=epsilonWord := by
  decide +kernel

def roundingRest (rest : Algebra Word) : Algebra Word :=
  {rest with literal := fun precision dtype x=>
    if x=0.000001 ∨ x=0.0000009999999974752427 then store32 epsilonWord
    else rest.literal precision dtype x}

def model (rest : Algebra Word) : Algebra Word :=
  VeriTile.Triton.FP.FA4Shape.withBf16Sums
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model
      (VeriTile.Triton.FP.PermuteProbabilityPair.model (roundingRest rest)))

theorem epsilon_literal (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0.000001=store32 epsilonWord := by
  have nonzero : (0.000001:ℝ)≠0 := by norm_num
  simp [model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    roundingRest,nonzero]

theorem epsilon_rounded_literal (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0.0000009999999974752427=store32 epsilonWord := by
  have nonzero : (0.0000009999999974752427:ℝ)≠0 := by norm_num
  simp [model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    roundingRest,nonzero]

theorem mul_comm (rest : Algebra Word) (p : Option ComputeDType) (x y : Word) :
    (model rest).binary p .real .mul x y=(model rest).binary p .real .mul y x :=
  congrArg store32 (FP.ScalarOpsLaws.mul_comm .ieeeValue x.f32 y.f32)

#axiomsClean epsilon_same_word
#axiomsClean epsilon_literal
#axiomsClean epsilon_rounded_literal
#axiomsClean mul_comm
end
end VeriTile.Triton.FP.FA4NativeNorm

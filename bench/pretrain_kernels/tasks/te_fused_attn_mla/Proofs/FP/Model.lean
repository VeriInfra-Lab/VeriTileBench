import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Overflow
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Triton.FP.TEMlaPair
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private abbrev Dot := @VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
private abbrev Scalar := @VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
private abbrev Word := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word

/-- The two checked-in tensor layouts use the same ordered FP32 dot
accumulation. The kernel decides whether the accumulator is stored in BF16. -/
def selected (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with literal := fun p d x =>
    if x=0.07216878364870323 then value32 coefficient32
    else if x= -338953138925153547590470800371487866880.0 then value32 (FP.Value.ofBits .fp32 0xff7f0000)
    else if x=0 then if d=.bf16 then value16 zero16 else value32 zero32
    else base.literal p d x}

def dot (rest : Algebra Carrier) (dtype : FloatDType) {m k n : Nat}
    (a : Values Carrier dtype.toTileDType [m,k])
    (b : Values Carrier dtype.toTileDType [k,n]) : Values Carrier .real [m,n] :=
  Dot (Scalar (Word rest)) dtype dtype [] a b

theorem dot_bf16 (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) :
    (selected rest).dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) a b=some (dot rest .bf16 a b) :=
  VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.dot_supported rest p a b

theorem dot_fp32 (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .real [m,k]) (b : Values Carrier .real [k,n]) :
    (selected rest).dotTyped p .fp32 .fp32 .fp32 {} (batch:=[]) a b=some (dot rest .fp32 a b) :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.supported
    (Word rest) p .fp32 .fp32 (Or.inr ⟨rfl,rfl⟩) (batch:=[]) a b

theorem dot_real (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .real [m,k]) (b : Values Carrier .real [k,n]) :
    (selected rest).dot p (batch:=[]) a b=some (dot rest .fp32 a b) := rfl

theorem scale_constant (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) :
    (selected rest).literal p d 0.07216878364870323=value32 coefficient32 := by simp [selected]

theorem mask_constant (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) :
    (selected rest).literal p d (-338953138925153547590470800371487866880.0)=value32
        (FP.Value.ofBits .fp32 0xff7f0000) := by
  have h : (-338953138925153547590470800371487866880.0 : ℝ) ≠ 0.07216878364870323 := by norm_num
  simp only [selected,h,if_false,if_true]

theorem zero_constant (rest : Algebra Carrier) (p : Option ComputeDType) :
    (selected rest).literal p .real 0=value32 zero32 := by
  have h : (0 : ℝ) ≠ 0.07216878364870323 := by norm_num
  have n : (0 : ℝ) ≠ -338953138925153547590470800371487866880.0 := by norm_num
  simp [selected,h,n]

theorem exp_zero_selected (rest : Algebra Carrier) (p : Option ComputeDType) :
    (selected rest).unary p .exp (value32 zero32) = value32 one32 :=
  congrArg value32 (exp_zero rest)

theorem exp_inf_selected (rest : Algebra Carrier) (p : Option ComputeDType) :
    (selected rest).unary p .exp (value32 inf32) = value32 zero32 :=
  congrArg value32 (exp_inf rest)

theorem exp_nan_selected (rest : Algebra Carrier) (p : Option ComputeDType) :
    (selected rest).unary p .exp (value32 nan32) = value32 nan32 :=
  congrArg value32 (exp_nan rest)

#axiomsClean dot_bf16
#axiomsClean dot_fp32
#axiomsClean dot_real
#axiomsClean scale_constant
#axiomsClean mask_constant
#axiomsClean zero_constant
#axiomsClean exp_zero_selected
#axiomsClean exp_inf_selected
#axiomsClean exp_nan_selected
end
end VeriTile.Triton.FP.TEMlaPair

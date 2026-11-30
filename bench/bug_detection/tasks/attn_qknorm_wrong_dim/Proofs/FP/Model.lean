import bench.bug_detection.tasks.attn_qknorm_wrong_dim.Proofs.FP.Source
import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Rules
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.QKNormDimension
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 6500000

abbrev p32 : Option ComputeDType := some .fp32
abbrev Welford := VeriTile.Triton.FP.LayerNormWelford.model
abbrev nan16 := FP.Value.qNaN .bf16

/-- Both paths share the same arithmetic, including the IEEE NaN result
of reciprocal square root on the canonical NaN. -/
def profile (rest : Algebra Carrier) : Algebra Carrier :=
  let base := Welford rest
  {base with unary := fun p op a =>
    match op with
    | .rsqrt => if a.2=nan32 then value32 nan32 else base.unary p op a
    | _ => base.unary p op a}

def dot (rest : Algebra Carrier) : Generic.DotOracle :=
  fun a b=>VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar
      (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word rest)) .bf16 .bf16 [] a b

theorem dot_supported (rest : Algebra Carrier) : Generic.DotSupport (profile rest) (dot rest) := by
  intro p m k n a b
  exact VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.dot_supported rest p a b

abbrev Ready (rest : Algebra Carrier) := Generic.Ready (profile rest) (dot rest) (dot_supported rest) 16 128

theorem epsilon_literal (rest : Algebra Carrier) :
    (profile rest).literal p32 .real 0.000001=value32 VeriTile.Triton.FP.LayerNormWelford.eps32 :=
  VeriTile.Triton.FP.LayerNormWelford.epsilon_literal rest p32

theorem eps_inverse (rest : Algebra Carrier) :
    (profile rest).unary p32 .rsqrt (value32 VeriTile.Triton.FP.LayerNormWelford.eps32)=
      value32 VeriTile.Triton.FP.LayerNormWelford.invEpsilon := by
  have distinct : VeriTile.Triton.FP.LayerNormWelford.eps32≠nan32 := by decide +kernel
  have step : (profile rest).unary p32 .rsqrt (value32 VeriTile.Triton.FP.LayerNormWelford.eps32)=
      (Welford rest).unary p32 .rsqrt (value32 VeriTile.Triton.FP.LayerNormWelford.eps32) := by
    change (if VeriTile.Triton.FP.LayerNormWelford.eps32=nan32 then value32 nan32
      else (Welford rest).unary p32 .rsqrt (value32 VeriTile.Triton.FP.LayerNormWelford.eps32))=_
    exact if_neg distinct
  exact step.trans (VeriTile.Triton.FP.LayerNormWelford.eps_rsqrt rest p32)

theorem nan_inverse (rest : Algebra Carrier) :
    (profile rest).unary p32 .rsqrt (value32 nan32)=value32 nan32 := by
  change (if nan32=nan32 then value32 nan32 else (Welford rest).unary p32 .rsqrt (value32 nan32))=_
  rw [if_pos rfl]

theorem exact_scale (rest : Algebra Carrier) :
    Generic.scale (profile rest) (dot rest) (dot_supported rest)=value32 scaleWord := by
  change Generic.scale (Welford rest) (dot rest) (dot_supported rest)=_
  unfold Generic.scale
  change (profile rest).cast p32 .real .real
    ((profile rest).binary p32 .real .pow ((profile rest).literal p32 .real 128)
      ((profile rest).literal p32 .real (-1/2)))=_
  have integer : (profile rest).literal p32 .real 128=value32 (FP.Value.ofBits .fp32 0x43000000) := by
    change (Welford rest).literal p32 .real 128=_
    norm_num [Welford,VeriTile.Triton.FP.LayerNormWelford.model,model]
  have half : (profile rest).literal p32 .real (-1/2)=value32 (FP.Value.ofBits .fp32 0xbf000000) := by
    change (Welford rest).literal p32 .real (-1/2)=_
    norm_num [Welford,VeriTile.Triton.FP.LayerNormWelford.model,model]
  rw [integer,half]
  rfl

#axiomsClean dot_supported
#axiomsClean eps_inverse
#axiomsClean nan_inverse
#axiomsClean exact_scale
end
end VeriTile.Triton.FP.QKNormDimension

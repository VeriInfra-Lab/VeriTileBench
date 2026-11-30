import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientWords
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Arithmetic
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000

theorem nan_gradient_scaled (rest : Algebra Carrier) :
    (selected rest).cast none .bf16 .bf16
      ((selected rest).binary none .bf16 .mul (value16 nan16)
        ((selected rest).cast none .real .bf16 ((selected rest).literal none .real 0.07216878364870323)))=
      value16 nan16 := by
  rw [scale_constant]
  exact congrArg value16 old_gradient_scale

theorem zero_gradient_scaled (rest : Algebra Carrier) :
    (selected rest).cast (some .fp32) .real .real
      ((selected rest).binary (some .fp32) .real .mul (value32 zero32)
        ((selected rest).literal (some .fp32) .real 0.07216878364870323))=value32 zero32 := by
  rw [scale_constant]
  exact congrArg value32 new_gradient_scale

theorem zero_gradient_masked (rest : Algebra Carrier) (m : Bool) :
    (selected rest).cast (some .fp32) .real .real
      (if m then (selected rest).literal (some .fp32) .real 0.0 else value32 zero32)=value32 zero32 := by
  have decimal : (0.0 : ℝ) = 0 := by norm_num
  cases m
  · rfl
  · simp only [if_true,decimal,zero_constant]
    rfl

#axiomsClean nan_gradient_scaled
#axiomsClean zero_gradient_scaled
#axiomsClean zero_gradient_masked
end
end VeriTile.Triton.FP.TEMlaPair.Forward

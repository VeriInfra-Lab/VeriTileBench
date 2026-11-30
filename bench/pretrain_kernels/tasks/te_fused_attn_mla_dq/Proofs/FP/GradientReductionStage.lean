import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientSoftmaxWords
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientSoftmaxStage
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 16000000

attribute [local irreducible] gradientRun ComputeKernel.surfaceBody
theorem gradient_reduction_stage (candidate : Bool) (rest : Algebra Carrier) (source : ComputeKernel)
    (p g dst : RegionName) (n : Nat) (extent : 16384≤n)
    (code : source.surfaceBody=(gradientWidth p g dst n).surfaceBody)
    (probFits : 131072≤gradientBounds p) (gradFits : 131072≤gradientBounds g)
    (output : n≤gradientBounds dst) (s : State Carrier)
    (prob : ∀ j : Fin 16384,
      (s.mem p j.val).read .real=value32 (blockProbability candidate (j.val/128) (j.val%128)))
    (grad : ∀ j : Fin 16384, (s.mem g j.val).read .real=value32 zero32) :
    ∃ t, Trace (selected rest) gradientBounds source.surfaceBody s t ∧
      (∀ j : Fin 16384, (t.mem dst j.val).read .real=value32 (scoreGradient candidate)) ∧
      (∀ r i, r≠dst → t.mem r i=s.mem r i) := by
  let t := gradientRun p g dst n (selected rest) s
  rw [code]
  refine ⟨t.val,⟨t.property,gradient_safe p g dst n (selected rest) s gradientBounds probFits gradFits output⟩,?_,?_⟩
  · intro j
    let ix : Fin n := ⟨j.val,j.isLt.trans_le extent⟩
    exact readCell (gradient_block_cell candidate rest p g dst n s ix j.isLt prob grad)
  · intro r i ne
    exact gradient_frame p g dst n (selected rest) s r i (Or.inl ne)

#axiomsClean gradient_reduction_stage
end
end VeriTile.Triton.FP.TEMlaPair.Forward

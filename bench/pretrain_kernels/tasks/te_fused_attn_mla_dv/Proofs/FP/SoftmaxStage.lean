import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.SoftmaxStage
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Softmax
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

attribute [local irreducible] softmaxRun ComputeKernel.surfaceBody
theorem dvalue_softmax_stage (candidate : Bool) (rest : Algebra Carrier) (source : ComputeKernel)
    (src dst : RegionName) (n : Nat) (extent : 16384 ≤ n)
    (code : source.surfaceBody=(softmaxWidth src dst n).surfaceBody)
    (input : 131072 ≤ bounds src) (output : n ≤ bounds dst) (s : State Carrier)
    (scores : ∀ j : Fin 16384, (s.mem src j.val).read .real=value32 (blockScore candidate (j.val/128) (j.val%128))) :
    ∃ t, Trace (selected rest) bounds source.surfaceBody s t ∧
      (∀ j : Fin 16384, (t.mem dst j.val).read .real=value32 (blockProbability candidate (j.val/128) (j.val%128))) ∧
      (∀ r i, r≠dst → t.mem r i=s.mem r i) := by
  let t := softmaxRun src dst n (selected rest) s
  rw [code]
  refine ⟨t.val,⟨t.property,softmax_safe src dst n (selected rest) s bounds input output⟩,?_,?_⟩
  · intro j
    let ix : Fin n := ⟨j.val,j.isLt.trans_le extent⟩
    exact readCell (softmax_block_cell candidate rest src dst n s ix j.isLt scores)
  · intro r i ne
    exact softmax_frame src dst n (selected rest) s r i (Or.inl ne)

#axiomsClean dvalue_softmax_stage
end
end VeriTile.Triton.FP.TEMlaPair.Forward

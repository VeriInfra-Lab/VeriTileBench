import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Part0
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Part4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 40000
private theorem layout : part 0 100 ++ (part 100 100 ++ (part 200 100 ++ (part 300 100 ++ (part 400 49)))) = donor := rfl
theorem transport {M : Algebra Word} {s t : State Word} (verified : Trace M former donor s t) : Trace M caps actual s t := by
  have all : Transfers M former caps donor := layout ▸ (append (Part0.bounded M) (append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (Part4.bounded M)))))
  exact identical ▸ (show Trace M caps donor s t from ⟨verified.ran, trace M former caps donor all s verified.safe⟩)
#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceExecution
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 35000

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (local_mla_fa4_te_rope_absorb_wgrad.ReferenceExecution.backend rest) WitnessInput.bounds
      Kernels.original.surfaceBody (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, trace, word⟩ := local_mla_fa4_te_rope_absorb_wgrad.ReferenceExecution.execute rest job
  exact ⟨t, ReferenceBody.transport trace, word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceExecution

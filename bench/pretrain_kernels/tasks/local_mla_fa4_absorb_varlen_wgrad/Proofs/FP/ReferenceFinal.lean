import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceAttentionAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceFinal

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 8200000

private abbrev body := Kernels.original.surfaceBody

private theorem layout :
    (body.drop 411).take 45 ++ body.drop 456 = body.drop 411 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (weights : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (body.drop 411) s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, adjoint, first⟩ := ReferenceAttentionAdjoint.execute rest s weights
  obtain ⟨t, finish, observed⟩ := ReferenceTail.execute rest a first
  exact ⟨t, pin (adjoint.concat finish) layout, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceFinal

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceFinal

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 11000000

private abbrev body := Kernels.original.surfaceBody

private theorem layout :
    body.take 182 ++ ((body.drop 182).take 229 ++ body.drop 411) = body := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) BufferBounds.bounds body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, initial, data⟩ := ReferencePrepared.execute rest s input
  obtain ⟨b, normalize, probabilities⟩ := ReferenceSoftmax.execute rest a data divisor
  obtain ⟨t, finish, observed⟩ := ReferenceFinal.execute rest b probabilities
  exact ⟨t, pin (initial.concat (normalize.concat finish)) layout, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceExecution

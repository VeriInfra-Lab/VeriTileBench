import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceHeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceWeightDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private abbrev body := Kernels.original.surfaceBody
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem layout :
    (body.drop 456).take 5 ++ ((body.drop 461).take 8 ++ (body.drop 469).take 4) = body.drop 456 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (scoreGradient : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (body.drop 456) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, packed, beforeDot⟩ := ReferenceHeadPack.execute rest s scoreGradient
  obtain ⟨b, dot, beforeStore⟩ := ReferenceWeightDot.execute rest a beforeDot
  obtain ⟨t, store, observed⟩ := ReferenceStore.execute rest b beforeStore
  exact ⟨t, pin (packed.concat (dot.concat store)) layout, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceTail

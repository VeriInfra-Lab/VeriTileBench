import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000

private abbrev body := Kernels.original.surfaceBody
private abbrev bounds := WitnessInput.bounds

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (backend rest) bounds body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, prefixRun, prepared, sink, mask⟩ := ReferencePrefix.execute rest s input
  obtain ⟨b, middle, score, saved⟩ := ReferenceAttention.execute rest a prepared sink mask
  obtain ⟨t, tail, result⟩ := ReferenceTail.execute rest b score saved
  exact ⟨t, concatenate_tail (body := body) (concatenate_prefix (body := body) prefixRun middle) tail, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceExecution

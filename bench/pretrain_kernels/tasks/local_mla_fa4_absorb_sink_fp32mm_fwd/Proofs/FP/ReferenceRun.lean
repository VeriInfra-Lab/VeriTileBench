import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.ReferenceSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.OriginalExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf nan16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.WitnessInput.bounds
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

namespace ReferenceRun

theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrelude.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds Kernels.original.surfaceBody s t ∧ t.mem "out" 0 = bf nan16 := by
  obtain ⟨t, ran, word⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.OriginalExecution.execute
      (EpilogueWords.with_log_and_exp rest) s input sink
  exact ⟨t, ReferenceSource.transfer (EpilogueWords.backend rest) ran, word⟩

#axiomsClean execute

end ReferenceRun

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ReferenceSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.OriginalExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ReferenceRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf nan16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open WitnessInput (bounds)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds Kernels.original.surfaceBody s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨t, reference, word⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.OriginalExecution.execute
      (EpilogueWords.with_log_and_exp rest) s inputs sink
  exact ⟨t, ReferenceSource.transfer (EpilogueWords.backend rest) reference, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ReferenceRun

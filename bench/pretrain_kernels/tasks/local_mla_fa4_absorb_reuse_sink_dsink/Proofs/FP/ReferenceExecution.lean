import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 17000000

abbrev backend := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SinkPreparation.backend

theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) ReferenceTransport.bounds Kernels.original.surfaceBody s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, execution, word⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceExecution.execute rest s inputs sink
  exact ⟨t, ReferenceTransport.transport (backend rest) s t execution, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.ReferenceExecution

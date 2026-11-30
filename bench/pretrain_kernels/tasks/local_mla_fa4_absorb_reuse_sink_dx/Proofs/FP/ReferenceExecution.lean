import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage00
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage01
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage02
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage03
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage04
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage05
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage06
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage07
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage08
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage09
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.ReferenceSource.Stage10
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (donorBody targetBody former limits slice)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

abbrev backend := local_mla_fa4_absorb_sink_dx.ReferenceExecution.backend
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem layout :
    (slice donorBody 0 64 ++
      (slice donorBody 64 64 ++
      (slice donorBody 128 64 ++
      (slice donorBody 192 64 ++
      (slice donorBody 256 64 ++
      (slice donorBody 320 64 ++
      (slice donorBody 384 64 ++
      (slice donorBody 448 64 ++
      (slice donorBody 512 64 ++
      (slice donorBody 576 64 ++
      slice donorBody 640 51)))))))))) = donorBody := rfl

private theorem source : donorBody = targetBody := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = nan := by
  let M := backend rest
  obtain ⟨t, ran, observed⟩ := local_mla_fa4_absorb_sink_dx.ReferenceExecution.execute rest s input sink
  have bounds : Transfers M former limits donorBody := by
    rw [← layout]
    exact (append (ReferenceSource.Stage00.bounded M)
      (append (ReferenceSource.Stage01.bounded M)
      (append (ReferenceSource.Stage02.bounded M)
      (append (ReferenceSource.Stage03.bounded M)
      (append (ReferenceSource.Stage04.bounded M)
      (append (ReferenceSource.Stage05.bounded M)
      (append (ReferenceSource.Stage06.bounded M)
      (append (ReferenceSource.Stage07.bounded M)
      (append (ReferenceSource.Stage08.bounded M)
      (append (ReferenceSource.Stage09.bounded M)
      (ReferenceSource.Stage10.bounded M)))))))))))
  exact ⟨t, source ▸ (show Trace M limits donorBody s t from
    ⟨ran.ran, trace M former limits donorBody bounds s ran.safe⟩), observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.ReferenceExecution

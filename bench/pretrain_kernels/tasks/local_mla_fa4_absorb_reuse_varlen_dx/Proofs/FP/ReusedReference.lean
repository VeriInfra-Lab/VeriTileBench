import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Prefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Softmax
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Writeback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedReference

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic bf nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open ReferenceTraceSource (donorBody targetBody slice former limits)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 22000000

private theorem donorBody_eq :
    (slice donorBody 0 180 ++
      (slice donorBody 180 165 ++
      (slice donorBody 345 111 ++
      (slice donorBody 456 128 ++
      (slice donorBody 584 84 ++
      (slice donorBody 668 87 ++
      (slice donorBody 755 9))))))) = donorBody := rfl

/-- Both declarations elaborate to the same ordered computation with identical names. -/
theorem sameSource : targetBody = donorBody := rfl

theorem capacities (M : Algebra Word) : Transfers M former limits donorBody :=
  donorBody_eq ▸ (append (ReferenceTraceSource.Prefix.bounded M)
      (append (ReferenceTraceSource.Projection.bounded M)
      (append (ReferenceTraceSource.Softmax.bounded M)
      (append (ReferenceTraceSource.Rotary.bounded M)
      (append (ReferenceTraceSource.Key.bounded M)
      (append (ReferenceTraceSource.Query.bounded M)
      ((ReferenceTraceSource.Writeback.bounded M))))))))

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (data : Inputs s)
    (sums : local_mla_fa4_absorb_varlen_dx.ReferenceTailDense.HasBf16Sums (arithmetic (primitive rest)))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf nan16 := by
  obtain ⟨t, ran, observed⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceExecution.execute rest
    s data sums divisor
  rw [sameSource]
  exact ⟨t, ⟨ran.ran, trace (backend rest) former limits donorBody (capacities (backend rest)) s ran.safe⟩,
    observed⟩

#axiomsClean sameSource
#axiomsClean capacities
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedReference

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.HeadMerge
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceWeightDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceStore
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceDerivativeSource.Narrow
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceDerivativeSource.Projected
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceDerivativeSource.Softmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceDerivativeSource.Scale
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceDerivativeSource.Head
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceAdjoints
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend (geometricInput)
open local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities (machine)
open ReferenceDerivativeSource (names limits donorBody targetBody slice)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 16500000

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (machine rest) limits targetBody (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let s := job.initial WitnessInput.sample
  obtain ⟨a, scored, probs⟩ := ReferenceScores.execute rest s (WitnessInput.parameters job)
  have atSource : (relabel names.symm a).mem "vsoftmax" 0 = fp nan32 := by
    change a.mem (names.regions "vsoftmax") 0 = _
    rw [show names.regions "vsoftmax" = "vsoftmax" by decide +kernel]
    exact probs 0 (by decide)
  let g := geometricInput rest
  obtain ⟨b, old, gradient⟩ := local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceAdjoints.execute g (relabel names.symm a) atSource
  have layout : slice donorBody 406 5 ++ (slice donorBody 411 21 ++ (slice donorBody 432 15 ++
      (slice donorBody 447 5 ++ slice donorBody 452 4))) = slice donorBody 406 50 := rfl
  open ReferenceDerivativeSource in
    have reverse := transfer (machine rest) _ _ a b (join Narrow.correspondence (join Projected.correspondence
      (join Softmax.correspondence (join Scale.correspondence Head.correspondence))))
      (FP.AbsorbCandidateBounds.append (Narrow.bounded _) (FP.AbsorbCandidateBounds.append (Projected.bounded _)
        (FP.AbsorbCandidateBounds.append (Softmax.bounded _) (FP.AbsorbCandidateBounds.append (Scale.bounded _) (Head.bounded _))))) (pin old layout.symm)
    have word : (relabel names b).mem "vbmm_4" 0 = bf (FP.Value.qNaN .bf16) := by
      have read := relabel_mem names b "vbmm_4" 0
      rw [show names.regions "vbmm_4" = "vbmm_4" by decide +kernel] at read
      exact read.trans gradient
    obtain ⟨c, joined, packed⟩ := HeadMerge.execute g _ word
    obtain ⟨e, dot, value⟩ := ReferenceWeightDot.execute g c packed
    obtain ⟨t, store, out⟩ := ReferenceStore.execute g e value
    exact ⟨t, pin (scored.concat (reverse.concat (joined.concat (dot.concat store)))) (by rfl), out⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceExecution

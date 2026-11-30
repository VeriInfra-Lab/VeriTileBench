import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp witnessRest)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

private abbrev source := ReferenceFrontSource.donor

private theorem layout :
    source.take 272 ++ (((source.drop 272).take 70) ++ (source.drop 342).take 40) =
      source.take 382 := by
  rw [List.take_add (l := source) (i := 272) (j := 110)]
  rw [List.take_add (l := source.drop 272) (i := 70) (j := 40)]
  simp only [List.drop_drop]

theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateProjection.Inputs s) :
    ∃ t, Trace (Models.referenceBackend rest) BufferBounds.bounds
      (Kernels.original.surfaceBody.take 382) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let seed := Models.referenceSeed rest
  let profile := AngleWords.profile (withKeyWidth (withSincos seed))
  obtain ⟨a, prep, data, trig⟩ := ReferenceProjection.execute seed s input
  obtain ⟨b, rotate, rotated⟩ := ReferenceRotation.execute (witnessRest profile) a data trig
  obtain ⟨t, score, overflow⟩ := DonorReferenceAttention.execute profile b rotated
  have run : Trace (Models.referenceBackend rest) ReferenceFrontSource.former
      (source.take 382) s t := pin (prep.concat (rotate.concat score)) layout
  have unchanged (z : State Word) : relabel ReferenceFrontSource.names z = z := by
    cases z <;> rfl
  have start : relabel ReferenceFrontSource.names.symm s = s := by
    cases s <;> rfl
  have moved := ReferenceFrontSource.execute (Models.referenceBackend rest) s t (start.symm ▸ run)
  exact ⟨t, unchanged t ▸ moved, overflow⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceForward

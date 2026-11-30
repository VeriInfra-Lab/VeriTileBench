import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedForwardNormalize
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateForwardJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.JoinNormalizer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.JoinedNormalizers

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx.CandidateForwardJoin
open CandidateTraceSource (names targetBody limits slice)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 16000000

abbrev chunk := slice targetBody 611 5

abbrev Joined (s : State Word) :=
  local_mla_fa4_absorb_varlen_dx.CandidateForwardJoin.Normalizers.Joined (relabel names.symm s)

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (first : ReusedForwardNormalize.Normalizers .first s)
    (middle : ReusedForwardNormalize.Normalizers .middle s)
    (last : ReusedForwardNormalize.Normalizers .last s) :
    ∃ t, Trace (backend rest) limits chunk s t ∧ Joined t := by
  obtain ⟨t, ran, logs⟩ := Normalizers.execute rest (relabel names.symm s) first middle last
  refine ⟨relabel names t, CandidateTraceSource.JoinNormalizer.transport (backend rest) s t ran, ?_⟩
  have inverse : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  change Normalizers.Joined (relabel names.symm (relabel names t))
  rw [inverse]
  exact logs

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.JoinedNormalizers

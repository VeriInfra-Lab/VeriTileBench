import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SavedPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SeparatedForwardSource.Absorb
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SeparatedForwardSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SeparatedForwardSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SeparatedForwardSource.Join
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.SeparatedForward
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand)
open local_mla_fa4_te_rope_absorb_reuse_wgrad
open SeparatedForwardSource (names limits targetBody donorBody slice)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
theorem zeroAt {m : Renaming} {s : State Word} {a b : RegionName} {n : Nat} (same : m.regions b = a)
    (data : ZeroMemory s a n) : ZeroMemory (relabel m.symm s) b n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  refine ⟨sign, ?_⟩
  change s.mem (m.regions b) i = _
  rw [same, word]

private theorem absorb (rest : Algebra Word) (a : State Word) (data : PreparedRotations.Fields a) :
    ∃ t, Trace (model rest) local_mla_fa4_te_rope_absorb_reuse_wgrad.WitnessInput.bounds (slice donorBody 301 4) a t ∧
      PreparedRotations.Fields t ∧ PreparedRotations.contents t := by
  open local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource in
    let m := local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource.names
    obtain ⟨t, product, words, _⟩ := local_mla_fa4_absorb_fwd.AbsorbedQuery.execute (PreparedRotations.machine rest)
      local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource.former (relabel m.symm a)
      (source_memory (names := m) (by decide +kernel) data.query) (source_memory (names := m) (by decide +kernel) data.keyHeads)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at product
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at product
    have ran := local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource.Absorb.transport (model rest) a t product
    exact ⟨_, ran, ⟨zero_keep ran (by decide +kernel) data.q, zero_keep ran (by decide +kernel) data.k,
      keep ran (by decide +kernel) data.query, keep ran (by decide +kernel) data.normalized,
      keep ran (by decide +kernel) data.keyHeads, keep ran (by decide +kernel) data.outputWeight,
      keep ran (by decide +kernel) data.rawKey⟩, target_memory (names := m) (by decide +kernel) words⟩

theorem execute (rest : Algebra Word) (s : State Word) (early : local_mla_fa4_te_rope_absorb_dx.CandidateHeadInputs.Result s) :
    ∃ t, Trace (model rest) limits (slice targetBody 301 206) s t ∧ CandidateAttention.heads t ∧ CandidateAttention.normalizers t := by
  let x := relabel names.symm s
  have inputs : PreparedRotations.Fields x :=
    ⟨zeroAt (m := names) (by decide +kernel) early.queryRotation, zeroAt (m := names) (by decide +kernel) early.keyRotation,
     source_memory (names := names) (by decide +kernel) early.projected.query,
     source_memory (names := names) (by decide +kernel) early.projected.normalized,
     source_memory (names := names) (by decide +kernel) early.projected.keyHeads,
     source_memory (names := names) (by decide +kernel) early.projected.outputWeight,
     source_memory (names := names) (by decide +kernel) early.projected.latent⟩
  obtain ⟨a, product, fields, q⟩ := absorb rest x inputs
  obtain ⟨t, work, heads, logs⟩ := CandidateAttention.execute rest a fields q
  have cut : slice donorBody 305 94 ++ (slice donorBody 399 94 ++ slice donorBody 493 14) = slice donorBody 305 202 := rfl
  open SeparatedForwardSource in
    have run := transfer _ _ _ s t (join Absorb.correspondence (join First.correspondence (join Second.correspondence Join.correspondence)))
      (FP.AbsorbCandidateBounds.append (Absorb.bounded _) (FP.AbsorbCandidateBounds.append (First.bounded _)
        (FP.AbsorbCandidateBounds.append (Second.bounded _) (Join.bounded _)))) (product.concat (pin work cut.symm))
    exact ⟨_, pin run (by rfl), target_memory (names := names) (by decide +kernel) heads,
      target_memory (names := names) (by decide +kernel) logs⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.SeparatedForward

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidatePrefixSource.Stage00
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidatePrefixSource.Stage01
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidatePrefixSource.Stage02
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidatePrefixSource.Stage03
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidatePrefixSource.Stage04
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateStem

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullCandidatePreparation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open FullCandidateRotation (finite_keep)
open CandidatePrefixSource (donorBody targetBody slice former limits)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 12500000

abbrev Prepared := FullCandidateStem.Projected

private theorem layout (p : List ComputeStmt) :
    slice p 0 64 ++ (slice p 64 64 ++ (slice p 128 64 ++ (slice p 192 64 ++ slice p 256 64))) =
    p.take 320 := by
  unfold slice
  simp only [List.drop_zero]
  rw [← List.drop_drop (i := 64) (j := 192), ← List.take_add,
    ← List.drop_drop (i := 64) (j := 128), ← List.take_add,
    ← List.drop_drop (i := 64) (j := 64), ← List.take_add, ← List.take_add]

private theorem match_source : donorBody.take 320 = targetBody.take 320 := rfl

attribute [local irreducible] local_mla_fa4_absorb_varlen_fwd.Kernels.candidate in
private theorem preparedForward (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) former (donorBody.take 320) s t ∧ Prepared t ∧
      ZeroMemory t "candidate_vcat_4" 65536 ∧ ZeroMemory t "candidate_vcat_5" 8192 := by
  obtain ⟨a, stem, data⟩ := FullCandidateStem.execute rest s divisor input
  obtain ⟨t, rotation, query, key⟩ := FullCandidateRotation.execute rest a data.query data.latent
    data.cosine data.sine
  exact ⟨t, concatenate_prefix (body := donorBody) (offset := 250) (count := 70) stem rotation,
    ⟨keep rotation (by decide +kernel) data.query, keep rotation (by decide +kernel) data.latent,
      keep rotation (by decide +kernel) data.normalized, keep rotation (by decide +kernel) data.keyHeads,
      keep rotation (by decide +kernel) data.outputWeight,
      finite_keep rotation (by decide +kernel) data.cosine, finite_keep rotation (by decide +kernel) data.sine,
      FullCandidateStem.keep_saved rotation data.saved (by decide +kernel)⟩,
    query, key⟩

#axiomsClean preparedForward

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits (targetBody.take 320) s t ∧ Prepared t ∧
      ZeroMemory t "candidate_vcat_4" 65536 ∧ ZeroMemory t "candidate_vcat_5" 8192 := by
  let M := backend rest
  obtain ⟨t, ran, prepared, query, key⟩ := preparedForward rest s input divisor
  have covered : Transfers M former limits (donorBody.take 320) := by
    rw [← layout donorBody]
    exact append (CandidatePrefixSource.Stage00.bounded M)
      (append (CandidatePrefixSource.Stage01.bounded M)
        (append (CandidatePrefixSource.Stage02.bounded M)
          (append (CandidatePrefixSource.Stage03.bounded M) (CandidatePrefixSource.Stage04.bounded M))))
  have checked : Trace M limits (donorBody.take 320) s t :=
    ⟨ran.ran, trace M former limits _ covered s ran.safe⟩
  exact ⟨t, match_source ▸ checked, prepared, query, key⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullCandidatePreparation

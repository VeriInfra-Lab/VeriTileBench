import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateFirstGradientSource.Delta
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateFirstGradientSource.Adjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateSecondGradientSource.Delta
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateSecondGradientSource.Adjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateBackward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateAdjoints

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstGradientSource (slice donorBody targetBody former limits)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

private def oldOffset : Sequence → Nat
  | .first => 451
  | .second => 574

private def offset : Sequence → Nat
  | .first => 585
  | .second => 708

private def names : Sequence → Renaming
  | .first => CandidateFirstGradientSource.names
  | .second => CandidateSecondGradientSource.names

private theorem numeric_layout (seq : Sequence) :
    slice donorBody (CandidateGradientScores.offset seq) 61 ++
      slice donorBody (CandidateInputAdjoint.QueryPass.offset seq) 37 =
      slice donorBody (oldOffset seq) 98 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
theorem numeric (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateGradientCastPass.Output seq s) (normalizers : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (backend rest) former (slice donorBody (oldOffset seq) 98) s t ∧ CandidateInputAdjoint.Ready seq t := by
  obtain ⟨a, deltas, delta, rebuilt, operands⟩ := CandidateDeltas.execute rest seq s casts normalizers
  obtain ⟨t, adjoints, found⟩ := CandidateInputAdjoint.execute rest seq a operands delta rebuilt
  exact ⟨t, pin (deltas.concat adjoints) (numeric_layout seq), found⟩

private theorem bind (seq : Sequence) :
    ProgramCorrespondence (names seq) (slice donorBody (oldOffset seq) 98) (slice targetBody (offset seq) 98) := by
  cases seq
  · exact CandidateFirstGradientSource.join CandidateFirstGradientSource.Delta.correspondence
      CandidateFirstGradientSource.Adjoint.correspondence
  · exact CandidateSecondGradientSource.join CandidateSecondGradientSource.Delta.correspondence
      CandidateSecondGradientSource.Adjoint.correspondence

private theorem bounds (M : Algebra Word) (seq : Sequence) :
    Transfers M former (sourceBounds (names seq) limits) (slice donorBody (oldOffset seq) 98) := by
  cases seq
  · exact append (CandidateFirstGradientSource.Delta.bounded M) (CandidateFirstGradientSource.Adjoint.bounded M)
  · exact append (CandidateSecondGradientSource.Delta.bounded M) (CandidateSecondGradientSource.Adjoint.bounded M)

private theorem source_casts {seq : Sequence} {s : State Word} (input : CandidateGradientCastPass.Output seq s) :
    CandidateGradientCastPass.Output seq (relabel (names seq).symm s) :=
  ⟨source_memory (names := names seq) (by cases seq <;> decide +kernel) input.query,
    source_memory (names := names seq) (by cases seq <;> decide +kernel) input.key,
    source_memory (names := names seq) (by cases seq <;> decide +kernel) input.value,
    source_memory (names := names seq) (by cases seq <;> decide +kernel) input.gradient,
    source_memory (names := names seq) (by cases seq <;> decide +kernel) input.output⟩

attribute [local irreducible] Kernels.candidate relabel in
private theorem adjoints (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateGradientCastPass.Output seq s) (normalizers : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 98) s t ∧ CandidateInputAdjoint.Ready seq t := by
  let M := backend rest
  obtain ⟨t, ran, words⟩ := numeric rest seq (relabel (names seq).symm s) (source_casts casts)
    (source_memory (names := names seq) (by cases seq <;> decide +kernel) normalizers)
  have safe := trace M former (sourceBounds (names seq) limits)
    (slice donorBody (oldOffset seq) 98) (bounds M seq) _ ran.safe
  exact ⟨relabel (names seq) t, (bind seq).transfer_trace M limits s t ran.ran safe,
    ⟨target_memory (names := names seq) (by cases seq <;> decide +kernel) words.query,
      target_memory (names := names seq) (by cases seq <;> decide +kernel) words.key,
      target_memory (names := names seq) (by cases seq <;> decide +kernel) words.value⟩⟩

private theorem layout (seq : Sequence) :
    slice targetBody (CandidateCasts.offset seq) 25 ++ slice targetBody (offset seq) 98 =
      slice targetBody (CandidateCasts.offset seq) 123 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : CandidateCasts.Ready s) (normalizers : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (CandidateCasts.offset seq) 123) s t ∧
      CandidateInputAdjoint.Ready seq t := by
  obtain ⟨a, casts, widened⟩ := CandidateCasts.execute rest seq s input
  obtain ⟨t, ran, ready⟩ := adjoints rest seq a widened (keep casts (by cases seq <;> decide +kernel) normalizers)
  exact ⟨t, pin (casts.concat ran) (layout seq), ready⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateAdjoints

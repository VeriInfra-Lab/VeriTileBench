import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateFirstAdjointSource.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateFirstAdjointSource.Delta
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateFirstAdjointSource.Gradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSecondAdjointSource.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSecondAdjointSource.Delta
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSecondAdjointSource.Gradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateAdjoints

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateAdjoints

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstAdjointSource (slice donorBody targetBody former limits)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

def offset : Sequence → Nat
  | .first => 456
  | .second => 579

private def previous : Sequence → Nat
  | .first => 426
  | .second => 549

def sourceMap : Sequence → Renaming
  | .first => CandidateFirstAdjointSource.names
  | .second => CandidateSecondAdjointSource.names

def region (seq : Sequence) (stage : CandidateAdjointNarrow.Stage) :=
  (sourceMap seq).regions (CandidateAdjointNarrow.output seq stage)

structure Ready (seq : Sequence) (s : State Word) : Prop where
  query : MemoryAs s (region seq .query) 196608 (fun _ => bf plus16)
  key : MemoryAs s (region seq .key) 196608 (fun _ => bf plus16)
  value : MemoryAs s (region seq .value) 131072 (fun _ => bf plus16)

private theorem numeric_layout (seq : Sequence) :
    slice donorBody (previous seq) 25 ++ slice donorBody (previous seq + 25) 98 =
      slice donorBody (previous seq) 123 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem numeric (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : CandidateGradientCastPass.Input s) (logs : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (backend rest) former (slice donorBody (previous seq) 123) s t ∧ CandidateInputAdjoint.Ready seq t := by
  obtain ⟨a, cast, words⟩ := CandidateGradientCastPass.execute rest seq s input
  have widened : Trace (backend rest) former (slice donorBody (previous seq) 25) s a := by
    cases seq <;> exact cast
  obtain ⟨t, ran, found⟩ := local_mla_fa4_absorb_lseonly_dx.CandidateAdjoints.numeric rest seq a words
    (keep widened (by cases seq <;> decide +kernel) logs)
  have backward : Trace (backend rest) former (slice donorBody (previous seq + 25) 98) a t := by
    cases seq <;> exact ran
  exact ⟨t, pin (widened.concat backward) (numeric_layout seq), found⟩

private theorem binding (seq : Sequence) :
    ProgramCorrespondence (sourceMap seq) (slice donorBody (previous seq) 123) (slice targetBody (offset seq) 123) := by
  cases seq
  · open CandidateFirstAdjointSource in
    exact join Casts.correspondence (join Delta.correspondence Gradient.correspondence)
  · open CandidateSecondAdjointSource in
    exact join Casts.correspondence (join Delta.correspondence Gradient.correspondence)

private theorem capacities (M : Algebra Word) (seq : Sequence) :
    Transfers M former (sourceBounds (sourceMap seq) limits) (slice donorBody (previous seq) 123) := by
  cases seq
  · open CandidateFirstAdjointSource in
    exact append (Casts.bounded M) (append (Delta.bounded M) (Gradient.bounded M))
  · open CandidateSecondAdjointSource in
    exact append (Casts.bounded M) (append (Delta.bounded M) (Gradient.bounded M))

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (words : CandidateForward.Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 123) s t ∧ Ready seq t := by
  let M := backend rest
  let names := sourceMap seq
  let seed := relabel names.symm s
  have operands : CandidateGradientCastPass.Input seed :=
    ⟨source_memory (names := names) (by cases seq <;> decide +kernel) words.query,
      source_memory (names := names) (by cases seq <;> decide +kernel) words.key,
      source_memory (names := names) (by cases seq <;> decide +kernel) words.values,
      source_memory (names := names) (by cases seq <;> decide +kernel) words.upstream,
      source_memory (names := names) (by cases seq <;> decide +kernel) words.joinedValues⟩
  have logs := CandidateGradientNormalizeWords.normalizers seed
    (source_memory (names := names) (by cases seq <;> decide +kernel) words.normalizers)
  obtain ⟨t, ran, found⟩ := numeric rest seq seed operands logs
  have safe := trace M former (sourceBounds names limits) _ (capacities M seq) _ ran.safe
  exact ⟨relabel names t, (binding seq).transfer_trace M limits s t ran.ran safe,
    ⟨target_memory (names := names) rfl found.query,
      target_memory (names := names) rfl found.key,
      target_memory (names := names) rfl found.value⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateAdjoints

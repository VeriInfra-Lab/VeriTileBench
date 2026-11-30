import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateFirstBackwardSource.Adjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateSecondBackwardSource.Adjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateAdjoints

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateAdjoints

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstBackwardSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 13000000

def sourceMap : Sequence → Renaming
  | .first => CandidateFirstBackwardSource.names
  | .second => CandidateSecondBackwardSource.names

def gradientPort (seq : Sequence) (side : CandidateAdjointNarrow.Stage) : RegionName :=
  (sourceMap seq).regions (CandidateAdjointNarrow.output seq side)

structure Ready (seq : Sequence) (s : State Word) : Prop where
  query : MemoryAs s (gradientPort seq .query) 196608 (fun _ => bf plus16)
  key : MemoryAs s (gradientPort seq .key) 196608 (fun _ => bf plus16)
  value : MemoryAs s (gradientPort seq .value) 131072 (fun _ => bf plus16)

private theorem load {s : State Word} (seq : Sequence) (w : CandidateCasts.Ready seq s) :
    CandidateGradientCastPass.Output seq (relabel (sourceMap seq).symm s) :=
  ⟨source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.query,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.key,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.value,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.upstream,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.output⟩

attribute [local irreducible] relabel in
private theorem after_casts (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateCasts.Ready seq s) (logs : CandidateAttention.LogSumExp s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (CandidateCasts.offset seq + 25) 98) s t ∧ Ready seq t := by
  let names := sourceMap seq
  let seed := relabel names.symm s
  have lse := CandidateGradientNormalizeWords.normalizers seed
    (source_memory (names := names) (by cases seq <;> decide +kernel) logs)
  obtain ⟨t, ran, data⟩ := local_mla_fa4_absorb_lseonly_dx.CandidateAdjoints.numeric rest seq seed
    (load seq casts) lse
  have trace : Trace (backend rest) limits (slice targetBody (CandidateCasts.offset seq + 25) 98) s (relabel names t) := by
    cases seq
    · exact CandidateFirstBackwardSource.Adjoint.transport (backend rest) s t ran
    · exact CandidateSecondBackwardSource.Adjoint.transport (backend rest) s t ran
  exact ⟨relabel names t, trace,
    ⟨target_memory (names := names) rfl data.query,
      target_memory (names := names) rfl data.key, target_memory (names := names) rfl data.value⟩⟩

private theorem layout (seq : Sequence) :
    slice targetBody (CandidateCasts.offset seq) 25 ++
        slice targetBody (CandidateCasts.offset seq + 25) 98 =
      slice targetBody (CandidateCasts.offset seq) 123 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (operands : CandidateProjections.Ready s) (heads : local_mla_fa4_absorb_lseonly_dx.ForwardHeadValues.Output s)
    (logs : CandidateAttention.LogSumExp s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (CandidateCasts.offset seq) 123) s t ∧ Ready seq t := by
  obtain ⟨a, widen, casts⟩ := CandidateCasts.execute rest seq s operands heads
  obtain ⟨t, ran, ready⟩ := after_casts rest seq a casts (keep widen (by cases seq <;> decide +kernel) logs)
  exact ⟨t, pin (widen.concat ran) (layout seq), ready⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateAdjoints

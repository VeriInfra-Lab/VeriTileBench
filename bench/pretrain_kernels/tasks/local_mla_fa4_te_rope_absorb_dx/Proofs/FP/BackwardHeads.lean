import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.HeadGradientWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.GradientArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateReversePhase
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.Project
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.BackwardHeads
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (keep16)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open NumericalModel (model scoreOperand)
open CandidateReversePhase (QueryPart KeyPart ValuePart Inputs)
open CandidateGradientSource (names limits targetBody slice)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 14500000
abbrev Coeff := local_mla_fa4_absorb_dx.CandidateHeadGradientWords.Coefficients
structure Half (seq : Sequence) (s : State Word) : Prop where
  query : QueryPart seq s
  key : KeyPart seq s
  value : ValuePart seq s
structure Result (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)
  sum : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)
  latent : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)

theorem phase (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) limits (slice targetBody (CandidateReversePhase.start seq) 123) s t ∧ Half seq t := by
  obtain ⟨a, start, delta⟩ := CandidateReversePhase.prepare rest seq s input
  obtain ⟨b, query, q, fields⟩ := CandidateReversePhase.query rest seq a delta
  obtain ⟨t, tail, k, v⟩ := CandidateReversePhase.keyValue rest seq b fields
  exact ⟨t, pin (start.concat (query.concat tail)) (by cases seq <;> rfl),
    ⟨keep tail (by cases seq <;> decide +kernel) q, k, v⟩⟩

theorem finish (rest : Algebra Word) (s : State Word) (left : Half .first s) (right : Half .second s) (coeff : Coeff s) :
    ∃ t, Trace (model rest) limits (slice targetBody 717 34) s t ∧ Result t := by
  let x := relabel names.symm s
  have a : local_mla_fa4_absorb_dx.CandidateInputAdjoint.Ready .first x :=
    ⟨source_memory (names := names) rfl left.query, source_memory (names := names) rfl left.key, source_memory (names := names) rfl left.value⟩
  have b : local_mla_fa4_absorb_dx.CandidateInputAdjoint.Ready .second x :=
    ⟨source_memory (names := names) rfl right.query, source_memory (names := names) rfl right.key, source_memory (names := names) rfl right.value⟩
  obtain ⟨c, merged, heads⟩ := HeadGradientWords.join (scoreOperand rest) x a b
  obtain ⟨t, projected, sum, latent⟩ := HeadGradientWords.heads (scoreOperand rest) c heads.key heads.value
    (keep merged (by decide +kernel) (source_memory (names := names) (by decide +kernel) coeff))
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at merged
  rw [NumericalModel.scores rest] at merged
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend
    (local_mla_fa4_hd256_absorb_dx.Arithmetic.withBf16Add (local_mla_fa4_hd256_absorb_dx.Arithmetic.withBf16Negate (scoreOperand rest)))) _ _ _ _ at projected
  rw [GradientArithmetic.basic rest] at projected
  open CandidateGradientSource in
    have ran := transfer _ _ _ s t (join Join.correspondence Project.correspondence)
      (FP.AbsorbCandidateBounds.append (Join.bounded _) (Project.bounded _)) (merged.concat projected)
    exact ⟨_, pin ran (by rfl), ⟨target_memory (names := names) (by decide +kernel) (keep projected (by decide +kernel) heads.query),
      target_memory (names := names) (by decide +kernel) sum, target_memory (names := names) (by decide +kernel) latent⟩⟩

theorem execute (rest : Algebra Word) (s : State Word) (ready : CandidateForward.Ready s) :
    ∃ t, Trace (model rest) limits (slice targetBody 471 280) s t ∧ Result t := by
  have data : Inputs s := ⟨ready.packed.query, ready.packed.key, ready.packed.values, ready.packed.gradient,
    ready.values, local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.normalizers s ready.normalizers⟩
  obtain ⟨a, first, left⟩ := phase rest .first s data
  obtain ⟨b, second, right⟩ := phase rest .second a
    ⟨keep16 first (by decide +kernel) data.query, keep16 first (by decide +kernel) data.key,
      keep first (by decide +kernel) data.values, keep first (by decide +kernel) data.gradient,
      keep first (by decide +kernel) data.output, keep first (by decide +kernel) data.logs⟩
  obtain ⟨t, last, result⟩ := finish rest b ⟨keep second (by decide +kernel) left.query,
    keep second (by decide +kernel) left.key, keep second (by decide +kernel) left.value⟩ right
    (keep (first.concat second) (by decide +kernel) ready.packed.projected.keyHeads)
  exact ⟨t, pin (first.concat (second.concat last)) (by rfl), result⟩
#axiomsClean phase
#axiomsClean finish
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.BackwardHeads

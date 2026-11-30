import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateFirstGradientSource.Inputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateSecondGradientSource.Inputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateHeadCast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend Query Key)
open local_mla_fa4_absorb_dx.CandidateGradientCastPass (Heads WideHeads WideZeros port Input Output)
open local_mla_fa4_absorb_dx.CandidateGradientFirstCasts (inputRegion stageRows)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstGradientSource (slice donorBody targetBody former limits)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 12500000

structure Ready (s : State Word) : Prop where
  query : Query s
  key : Key s
  values : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)
  upstream : CandidateProjections.Gradient s
  headOutput : MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16)

structure Widened (seq : Sequence) (s : State Word) : Prop where
  query : WideHeads s (port seq .query) Bool.true
  key : WideHeads s (port seq .key) Bool.false
  values : WideZeros s seq .value
  upstream : WideZeros s seq .upstream

def offset : Sequence → Nat
  | .first => 560
  | .second => 683

private def oldOffset : Sequence → Nat
  | .first => 426
  | .second => 549

private def names : Sequence → Renaming
  | .first => CandidateFirstGradientSource.names
  | .second => CandidateSecondGradientSource.names

private theorem query_cast (rest : Algebra Word) (seq : Sequence) (s : State Word) (value : Query s) :
    ∃ t, Trace (backend rest) former (slice donorBody (oldOffset seq) 5) s t ∧
      WideHeads t (port seq .query) Bool.true := by
  cases seq
  · exact CandidateGradientFirstWords.heads rest s Bool.true value
  · exact CandidateGradientSecondWords.heads rest s Bool.true value

private theorem key_cast (rest : Algebra Word) (seq : Sequence) (s : State Word) (value : Key s) :
    ∃ t, Trace (backend rest) former (slice donorBody (oldOffset seq+5) 5) s t ∧
      WideHeads t (port seq .key) Bool.false := by
  cases seq
  · exact CandidateGradientFirstWords.heads rest s Bool.false value
  · exact CandidateGradientSecondWords.heads rest s Bool.false value

private theorem value_cast (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (value : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) former (slice donorBody (oldOffset seq+10) 5) s t ∧ WideZeros t seq .value := by
  cases seq
  · exact CandidateGradientFirstWords.zeros rest s .value value
  · exact CandidateGradientSecondWords.zeros rest s .value value

private theorem upstream_cast (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (value : CandidateProjections.Gradient s) :
    ∃ t, Trace (backend rest) former (slice donorBody (oldOffset seq+15) 5) s t ∧ WideZeros t seq .upstream := by
  cases seq
  · exact CandidateGradientFirstWords.zeros rest s .upstream value
  · exact CandidateGradientSecondWords.zeros rest s .upstream value

private theorem numeric_layout (seq : Sequence) :
    slice donorBody (oldOffset seq) 5 ++ (slice donorBody (oldOffset seq+5) 5 ++
      (slice donorBody (oldOffset seq+10) 5 ++ slice donorBody (oldOffset seq+15) 5)) =
      slice donorBody (oldOffset seq) 20 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
theorem numeric (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (q : Query s) (k : Key s) (v : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16))
    (g : CandidateProjections.Gradient s) :
    ∃ t, Trace (backend rest) former (slice donorBody (oldOffset seq) 20) s t ∧ Widened seq t := by
  obtain ⟨a, qry, query⟩ := query_cast rest seq s q
  obtain ⟨b, keyRun, key⟩ := key_cast rest seq a (keep qry (by cases seq <;> decide +kernel) k)
  obtain ⟨c, valueRun, values⟩ := value_cast rest seq b
    (keep (qry.concat keyRun) (by cases seq <;> decide +kernel) v)
  obtain ⟨t, upstreamRun, upstream⟩ := upstream_cast rest seq c
    (keep (qry.concat (keyRun.concat valueRun)) (by cases seq <;> decide +kernel) g)
  have tail := valueRun.concat upstreamRun
  exact ⟨t, pin (qry.concat (keyRun.concat tail)) (numeric_layout seq),
    ⟨keep (keyRun.concat tail) (by cases seq <;> decide +kernel) query,
      keep tail (by cases seq <;> decide +kernel) key,
      keep upstreamRun (by cases seq <;> decide +kernel) values, upstream⟩⟩

attribute [local irreducible] relabel Kernels.candidate in
private theorem widen_inputs (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 20) s t ∧ Widened seq t := by
  let rename := names seq
  obtain ⟨t, ran, words⟩ := numeric rest seq (relabel rename.symm s)
    (source_memory (names := rename) (by cases seq <;> decide +kernel) input.query)
    (source_memory (names := rename) (by cases seq <;> decide +kernel) input.key)
    (source_memory (names := rename) (by cases seq <;> decide +kernel) input.values)
    (source_memory (names := rename) (by cases seq <;> decide +kernel) input.upstream)
  have trace : Trace (backend rest) limits (slice targetBody (offset seq) 20) s (relabel rename t) := by
    cases seq
    · exact CandidateFirstGradientSource.Inputs.transport (backend rest) s t ran
    · exact CandidateSecondGradientSource.Inputs.transport (backend rest) s t ran
  exact ⟨relabel rename t, trace,
    ⟨target_memory (names := rename) (by cases seq <;> decide +kernel) words.query,
      target_memory (names := rename) (by cases seq <;> decide +kernel) words.key,
      target_memory (names := rename) (by cases seq <;> decide +kernel) words.values,
      target_memory (names := rename) (by cases seq <;> decide +kernel) words.upstream⟩⟩

private theorem layout (seq : Sequence) :
    slice targetBody (offset seq) 20 ++ slice targetBody (CandidateHeadCast.offset seq) 5 =
      slice targetBody (offset seq) 25 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 25) s t ∧ Output seq t := by
  obtain ⟨a, inputs, words⟩ := widen_inputs rest seq s input
  obtain ⟨t, headRun, output⟩ := CandidateHeadCast.execute rest seq a
    (keep inputs (by cases seq <;> decide +kernel) input.headOutput)
  exact ⟨t, pin (inputs.concat headRun) (layout seq),
    ⟨keep headRun (by cases seq <;> decide +kernel) words.query,
      keep headRun (by cases seq <;> decide +kernel) words.key,
      keep headRun (by cases seq <;> decide +kernel) words.values,
      keep headRun (by cases seq <;> decide +kernel) words.upstream, output⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateCasts

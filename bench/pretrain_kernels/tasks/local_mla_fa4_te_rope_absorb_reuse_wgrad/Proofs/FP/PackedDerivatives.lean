import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateReversePhase
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.PackedDerivatives
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory source_memory)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head16 Head32 keep32)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx
open local_mla_fa4_te_rope_absorb_dx
open local_mla_fa4_te_rope_absorb_dx.CandidateGradientSource (names former limits targetBody donorBody slice capacity transfer)
open local_mla_fa4_te_rope_absorb_dx.CandidateReversePhase (pass start AdjointInputs)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 16000000
private abbrev act (seq : Sequence) (i n : Nat) := slice targetBody (start seq + i) n
abbrev wide (seq : Sequence) (stage : CandidateGradientFirstCasts.Stage) (s : State Word) :=
  MemoryAs s (names.regions (CandidateGradientCastPass.port seq stage)) 131072 (fun _ => fp zero32)
structure Casts (seq : Sequence) (s : State Word) : Prop where
  query : Head32 s (CandidateScorePass.wideQ (pass seq)) 196608 Bool.true
  key : Head32 s (CandidateScorePass.wideK (pass seq)) 196608 Bool.false
  value : wide seq .value s
  gradient : wide seq .upstream s

private theorem zeros (rest : Algebra Word) (seq : Sequence) (s : State Word) (v : CandidatePacked.Values s) (g : CandidatePacked.Gradient s) :
    ∃ t, Trace (model rest) limits (act seq 10 10) s t ∧ wide seq .value t ∧ wide seq .upstream t := by
  let x := relabel names.symm s
  let M := scoreOperand rest
  cases seq
  · obtain ⟨c, vr, value⟩ := CandidateGradientFirstWords.zeros M x .value (source_memory (names := names) (by decide +kernel) v)
    obtain ⟨t, gr, gradient⟩ := CandidateGradientFirstWords.zeros M c .upstream
      (keep vr (by decide +kernel) (source_memory (names := names) (by decide +kernel) g))
    have binding : ProgramCorrespondence names (slice donorBody 436 10) (slice targetBody 481 10) := by prove_gradient_correspondence
    have space : FP.AbsorbCandidateBounds.Transfers (model rest) former (sourceBounds names limits) (slice donorBody 436 10) := by
      intro stmt member
      apply CandidateGradientSource.FirstZeroCasts.bounded _ stmt
      rw [show slice donorBody 436 15 = slice donorBody 436 10 ++ slice donorBody 446 5 by rfl]
      exact List.mem_append_left _ member
    have old : Trace (local_mla_fa4_absorb_dx.CandidateScores.backend M) former (slice donorBody 436 10) x t := pin (vr.concat gr) (by rfl)
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at old
    exact ⟨_, transfer _ _ _ s t binding space old, target_memory (names := names) rfl (keep gr (by decide +kernel) value),
      target_memory (names := names) rfl gradient⟩
  · obtain ⟨c, vr, value⟩ := CandidateGradientSecondWords.zeros M x .value (source_memory (names := names) (by decide +kernel) v)
    obtain ⟨t, gr, gradient⟩ := CandidateGradientSecondWords.zeros M c .upstream
      (keep vr (by decide +kernel) (source_memory (names := names) (by decide +kernel) g))
    have binding : ProgramCorrespondence names (slice donorBody 559 10) (slice targetBody 604 10) := by prove_gradient_correspondence
    have space : FP.AbsorbCandidateBounds.Transfers (model rest) former (sourceBounds names limits) (slice donorBody 559 10) := by
      intro stmt member
      apply CandidateGradientSource.SecondZeroCasts.bounded _ stmt
      rw [show slice donorBody 559 15 = slice donorBody 559 10 ++ slice donorBody 569 5 by rfl]
      exact List.mem_append_left _ member
    have old : Trace (local_mla_fa4_absorb_dx.CandidateScores.backend M) former (slice donorBody 559 10) x t := pin (vr.concat gr) (by rfl)
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at old
    exact ⟨_, transfer _ _ _ s t binding space old, target_memory (names := names) rfl (keep gr (by decide +kernel) value),
      target_memory (names := names) rfl gradient⟩
theorem cast (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (q : Head16 s "candidate_vcat_3" 393216 Bool.true) (k : Head16 s "candidate_vcat_4" 393216 Bool.false)
    (v : CandidatePacked.Values s) (g : CandidatePacked.Gradient s) :
    ∃ t, Trace (model rest) limits (act seq 0 20) s t ∧ Casts seq t := by
  obtain ⟨a, packed, qw, kw⟩ := CandidateScorePass.widen rest (pass seq) s q k
  obtain ⟨t, second, values, grad⟩ := zeros rest seq a (keep packed (by cases seq <;> decide +kernel) v)
    (keep packed (by cases seq <;> decide +kernel) g)
  exact ⟨t, pin (packed.concat second) (by cases seq <;> rfl), ⟨keep32 second (by cases seq <;> decide +kernel) qw,
    keep32 second (by cases seq <;> decide +kernel) kw, values, grad⟩⟩

theorem reduce (rest : Algebra Word) (seq : Sequence) (s : State Word) (data : Casts seq s)
    (outputs : wide seq .output s) (logs : CandidateGradientNormalizeWords.LogNormalizers s) :
    ∃ t, Trace (model rest) limits (act seq 25 61) s t ∧ AdjointInputs seq t := by
  obtain ⟨c, scored, masked⟩ := CandidateScorePass.scores rest (pass seq) s data.query data.key
  let x := relabel names.symm c
  have zv : DerivativeOperands.ZerosAt seq x :=
    ⟨source_memory (names := names) rfl (keep scored (by cases seq <;> decide +kernel) data.value),
     source_memory (names := names) rfl (keep scored (by cases seq <;> decide +kernel) data.gradient),
     source_memory (names := names) rfl (keep scored (by cases seq <;> decide +kernel) outputs)⟩
  obtain ⟨t, work, delta, prob⟩ := DerivativeOperands.deltas (scoreOperand rest) seq x
    (source_memory (names := names) (by cases seq <;> decide +kernel) masked)
    (source_memory (names := names) (by decide +kernel) (keep scored (by cases seq <;> decide +kernel) logs)) zv
  rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at work
  have reduced : Trace (model rest) limits (act seq 51 35) c (relabel names t) := by
    cases seq
    · exact CandidateGradientSource.FirstDeltas.transport _ c t work
    · exact CandidateGradientSource.SecondDeltas.transport _ c t work
  have run := scored.concat reduced
  exact ⟨_, pin run (by cases seq <;> rfl), ⟨keep32 run (by cases seq <;> decide +kernel) data.query,
    keep32 run (by cases seq <;> decide +kernel) data.key,
    target_memory (names := names) rfl delta, target_memory (names := names) rfl prob,
    keep run (by cases seq <;> decide +kernel) data.gradient⟩⟩
#axiomsClean cast
#axiomsClean reduce
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.PackedDerivatives

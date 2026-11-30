import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.DerivativeOperands
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.HeadAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.FirstZeroCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.FirstDeltas
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.FirstQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.FirstKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.SecondZeroCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.SecondDeltas
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.SecondQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateGradientSource.SecondKeyValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateReversePhase
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head16 Head32 keep16 keep32)
open local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateScores (at_wide)
open local_mla_fa4_absorb_dx
open CandidateGradientCastPass (port WideZeros)
open CandidateGradientSource (names former limits donorBody targetBody slice)
open NumericalModel (model scoreOperand)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 19000000
def pass : Sequence → CandidateScorePass.Pass
  | .first => .firstGradient
  | .second => .secondGradient
def start (seq : Sequence) := CandidateScorePass.start (pass seq)
private abbrev pos (seq : Sequence) (n : Nat) := start seq + n
private abbrev actual (seq : Sequence) (skip width : Nat) := CandidateGradientSource.slice CandidateGradientSource.targetBody (pos seq skip) width
private abbrev raw (s : State Word) := relabel names.symm s
abbrev Delta (seq : Sequence) (s : State Word) := MemoryAs s (names.regions (CandidateGradientDerivative.output seq .multiply)) 131072 (fun _ => fp zero32)
abbrev Rebuilt (seq : Sequence) (s : State Word) := MemoryAs s (names.regions (CandidateGradientNormalize.output seq .exp)) 131072
  (fun i => fp (CandidateGradientNormalizeWords.probability i))
abbrev WideGradient (seq : Sequence) (s : State Word) := MemoryAs s (names.regions (port seq .upstream)) 131072 (fun _ => fp zero32)
abbrev QueryPart (seq : Sequence) (s : State Word) := MemoryAs s (names.regions (CandidateAdjointNarrow.output seq .query)) 196608 (fun _ => bf plus16)
abbrev KeyPart (seq : Sequence) (s : State Word) := MemoryAs s (names.regions (CandidateAdjointNarrow.output seq .key)) 196608 (fun _ => bf plus16)
abbrev ValuePart (seq : Sequence) (s : State Word) := MemoryAs s (names.regions (CandidateAdjointNarrow.output seq .value)) 131072 (fun _ => bf plus16)

structure Inputs (s : State Word) : Prop where
  query : Head16 s "candidate_vcat_3" 393216 Bool.true
  key : Head16 s "candidate_vcat_4" 393216 Bool.false
  values : CandidatePacked.Values s
  gradient : CandidatePacked.Gradient s
  output : CandidateForward.Joined s
  logs : CandidateGradientNormalizeWords.LogNormalizers s

structure AdjointInputs (seq : Sequence) (s : State Word) : Prop where
  query : Head32 s (CandidateScorePass.wideQ (pass seq)) 196608 Bool.true
  key : Head32 s (CandidateScorePass.wideK (pass seq)) 196608 Bool.false
  delta : Delta seq s
  weights : Rebuilt seq s
  upstream : WideGradient seq s

private theorem zeroCasts (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (values : CandidatePacked.Values s) (up : CandidatePacked.Gradient s) (out : CandidateForward.Joined s) :
    ∃ t, Trace (model rest) limits (actual seq 10 15) s (relabel names t) ∧ DerivativeOperands.ZerosAt seq t := by
  obtain ⟨t, old, zeros⟩ := DerivativeOperands.casts (scoreOperand rest) seq (raw s)
    (source_memory (names := names) (by decide +kernel) values)
    (source_memory (names := names) (by decide +kernel) up) (source_memory (names := names) (by decide +kernel) out)
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at old
  rw [NumericalModel.scores rest] at old
  refine ⟨t, ?_, zeros⟩
  cases seq
  · exact CandidateGradientSource.FirstZeroCasts.transport _ s t old
  · exact CandidateGradientSource.SecondZeroCasts.transport _ s t old

private theorem carry {M : Algebra Word} {code : List ComputeStmt} {s t : State Word} {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code (relabel names s) t) (unchanged : code.all (avoids (names.regions r)) = Bool.true)
    (data : MemoryAs s r n f) : MemoryAs (raw t) r n f :=
  source_memory (names := names) rfl (keep ran unchanged (target_memory (names := names) rfl data))

theorem prepare (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) limits (actual seq 0 86) s t ∧ AdjointInputs seq t := by
  obtain ⟨a, widened, q, k⟩ := CandidateScorePass.widen rest (pass seq) s input.query input.key
  obtain ⟨b, casts, z⟩ := zeroCasts rest seq a
    (keep widened (by cases seq <;> decide +kernel) input.values)
    (keep widened (by cases seq <;> decide +kernel) input.gradient) (keep widened (by cases seq <;> decide +kernel) input.output)
  obtain ⟨c, scored, mask⟩ := CandidateScorePass.scores rest (pass seq) (relabel names b)
    (keep32 casts (by cases seq <;> decide +kernel) q) (keep32 casts (by cases seq <;> decide +kernel) k)
  have pre := widened.concat (casts.concat scored)
  have logs : CandidateDeltas.LogNormalizers (raw c) := source_memory (names := names) (by decide +kernel)
    (keep pre (by cases seq <;> decide +kernel) input.logs)
  have masked : CandidateGradientNormalizeWords.MaskedScores (raw c) seq :=
    source_memory (names := names) (by cases seq <;> decide +kernel) mask
  have zc : DerivativeOperands.ZerosAt seq (raw c) :=
    ⟨carry scored (by cases seq <;> decide +kernel) z.value, carry scored (by cases seq <;> decide +kernel) z.gradient,
     carry scored (by cases seq <;> decide +kernel) z.output⟩
  obtain ⟨t, old, delta, prob⟩ := DerivativeOperands.deltas (scoreOperand rest) seq (raw c) masked logs zc
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at old
  rw [NumericalModel.scores rest] at old
  have reduced : Trace (model rest) limits (actual seq 51 35) c (relabel names t) := by
    cases seq
    · exact CandidateGradientSource.FirstDeltas.transport _ c t old
    · exact CandidateGradientSource.SecondDeltas.transport _ c t old
  have restRun := casts.concat (scored.concat reduced)
  have grad : WideGradient seq (relabel names b) := by
    cases seq <;> exact target_memory (names := names) rfl z.gradient
  exact ⟨_, pin (widened.concat restRun) (by cases seq <;> rfl),
    ⟨keep32 restRun (by cases seq <;> decide +kernel) q, keep32 restRun (by cases seq <;> decide +kernel) k,
     target_memory (names := names) rfl delta, target_memory (names := names) rfl prob,
     keep (scored.concat reduced) (by cases seq <;> decide +kernel) grad⟩⟩

theorem query (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : AdjointInputs seq s) :
    ∃ t, Trace (model rest) limits (actual seq 86 14) s t ∧ QueryPart seq t ∧ AdjointInputs seq t := by
  obtain ⟨t, old, word⟩ := HeadAdjoints.query (scoreOperand rest) seq (raw s)
    (source_memory (names := names) rfl input.delta)
    (at_wide (m := names.symm) (by cases seq <;> decide +kernel) input.key)
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at old
  rw [NumericalModel.scores rest] at old
  have ran : Trace (model rest) limits (actual seq 86 14) s (relabel names t) := by
    cases seq
    · exact CandidateGradientSource.FirstQuery.transport _ s t old
    · exact CandidateGradientSource.SecondQuery.transport _ s t old
  exact ⟨_, ran, target_memory (names := names) rfl word,
    ⟨keep32 ran (by cases seq <;> decide +kernel) input.query, keep32 ran (by cases seq <;> decide +kernel) input.key,
     keep ran (by cases seq <;> decide +kernel) input.delta, keep ran (by cases seq <;> decide +kernel) input.weights,
     keep ran (by cases seq <;> decide +kernel) input.upstream⟩⟩

theorem keyValue (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : AdjointInputs seq s) :
    ∃ t, Trace (model rest) limits (actual seq 100 23) s t ∧ KeyPart seq t ∧ ValuePart seq t := by
  have grad : WideZeros (raw s) seq .upstream := by cases seq <;> exact source_memory (names := names) rfl input.upstream
  obtain ⟨t, old, k, v⟩ := HeadAdjoints.keyValue (scoreOperand rest) seq (raw s)
    (source_memory (names := names) rfl input.delta)
    (at_wide (m := names.symm) (by cases seq <;> decide +kernel) input.query)
    (source_memory (names := names) rfl input.weights) grad
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at old
  rw [NumericalModel.scores rest] at old
  have ran : Trace (model rest) limits (actual seq 100 23) s (relabel names t) := by
    cases seq
    · exact CandidateGradientSource.FirstKeyValue.transport _ s t old
    · exact CandidateGradientSource.SecondKeyValue.transport _ s t old
  exact ⟨_, ran, target_memory (names := names) rfl k, target_memory (names := names) rfl v⟩
#axiomsClean prepare
#axiomsClean query
#axiomsClean keyValue
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateReversePhase

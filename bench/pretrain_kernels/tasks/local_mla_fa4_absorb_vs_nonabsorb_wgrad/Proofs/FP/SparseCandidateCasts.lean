import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientFirstWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientSecondWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseGradientProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateCasts

open VeriTile Triton FP.Structural
open local_mla_fa4_absorb_dx
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf headLane headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open CandidateScores (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateGradientFirstCasts (Stage inputRegion stageRows)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

def offset : Sequence → Stage → Nat
  | .first => CandidateGradientFirstCasts.offset
  | .second => CandidateGradientSecondCasts.offset

def port : Sequence → Stage → RegionName
  | .first => CandidateGradientFirstCasts.outputRegion
  | .second => CandidateGradientSecondCasts.outputRegion

private abbrev limits := WitnessBounds.bounds
private abbrev candidate := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
private abbrev slice (offset count : Nat) := (candidate.drop offset).take count
private abbrev code (seq : Sequence) (stage : Stage) := slice (offset seq stage) 5

abbrev Heads (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 393216 (fun i => bf (headLane query (decide (i % 192 = 0))))

abbrev WideHeads (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 196608 (fun i => fp (headLane32 query (decide (i % 192 = 0))))

abbrev Zeros (s : State Word) (r : RegionName) :=
  MemoryAs s r 262144 (fun _ => bf plus16)

abbrev WideZeros (s : State Word) (seq : Sequence) (stage : Stage) :=
  MemoryAs s (port seq stage) (stageRows stage) (fun _ => fp zero32)

abbrev SparseUpstreamWord (s : State Word) :=
  MemoryAs s (inputRegion .upstream) 262144 (fun i => bf (SparseGradientProjection.projectedGradient i))

def upstreamAddress : Sequence → Nat → Nat
  | .first => CandidateGradientFirstCasts.address .upstream
  | .second => CandidateGradientSecondCasts.address .upstream

def wideUpstream (seq : Sequence) (i : Nat) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (SparseGradientProjection.projectedGradient (upstreamAddress seq i))

abbrev SparseWide (s : State Word) (seq : Sequence) :=
  MemoryAs s (port seq .upstream) (stageRows .upstream) (fun i => fp (wideUpstream seq i))

structure Input (s : State Word) : Prop where
  query : Heads s (inputRegion .query) Bool.true
  key : Heads s (inputRegion .key) Bool.false
  value : Zeros s (inputRegion .value)
  gradient : SparseUpstreamWord s
  output : Zeros s (inputRegion .output)

structure Output (seq : Sequence) (s : State Word) : Prop where
  query : WideHeads s (port seq .query) Bool.true
  key : WideHeads s (port seq .key) Bool.false
  value : WideZeros s seq .value
  gradient : SparseWide s seq
  output : WideZeros s seq .output

private theorem query_cast (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (word : Heads s (inputRegion .query) Bool.true) :
    ∃ t, Trace (backend rest) limits (code seq .query) s t ∧ WideHeads t (port seq .query) Bool.true := by
  cases seq
  · exact CandidateGradientFirstWords.heads rest s Bool.true word
  · exact CandidateGradientSecondWords.heads rest s Bool.true word

private theorem key_cast (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (word : Heads s (inputRegion .key) Bool.false) :
    ∃ t, Trace (backend rest) limits (code seq .key) s t ∧ WideHeads t (port seq .key) Bool.false := by
  cases seq
  · exact CandidateGradientFirstWords.heads rest s Bool.false word
  · exact CandidateGradientSecondWords.heads rest s Bool.false word

private theorem zero_cast (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word)
    (word : MemoryAs s (inputRegion stage) (2 * stageRows stage) (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (code seq stage) s t ∧ WideZeros t seq stage := by
  cases seq
  · exact CandidateGradientFirstWords.zeros rest s stage word
  · apply CandidateGradientSecondWords.zeros rest s stage
    cases stage <;> exact word

private theorem upstream_cast (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (sparse : SparseUpstreamWord s) :
    ∃ t, Trace (backend rest) limits (code seq .upstream) s t ∧ SparseWide t seq := by
  cases seq
  · obtain ⟨t, ran, result⟩ := CandidateGradientFirstCasts.execute (backend rest) .upstream s
    refine ⟨t, ran, ?_⟩
    intro i inside
    change t.mem (CandidateGradientFirstCasts.outputRegion .upstream) i = fp (wideUpstream .first i)
    rw [result i inside]
    dsimp only
    have datum := sparse _ (CandidateGradientFirstCasts.address_fit .upstream i)
    change s.mem (CandidateGradientFirstCasts.inputRegion .upstream)
      (CandidateGradientFirstCasts.address .upstream i) = _ at datum
    rw [datum]
    simp only [CandidateGradientFirstCasts.widened, read_bf]
    rfl
  · obtain ⟨t, ran, result⟩ := CandidateGradientSecondCasts.execute (backend rest) .upstream s
    refine ⟨t, ran, ?_⟩
    intro i inside
    change t.mem (CandidateGradientSecondCasts.outputRegion .upstream) i = fp (wideUpstream .second i)
    rw [result i inside]
    dsimp only
    have datum := sparse _ (CandidateGradientSecondCasts.address_fit .upstream i)
    change s.mem (CandidateGradientSecondCasts.inputRegion .upstream)
      (CandidateGradientSecondCasts.address .upstream i) = _ at datum
    rw [datum]
    simp only [CandidateGradientFirstCasts.widened, read_bf]
    rfl

private theorem keeps_input (seq : Sequence) (a b : Stage) :
    (code seq a).all (avoids (inputRegion b)) = Bool.true := by
  cases seq <;> cases a <;> cases b <;> decide +kernel

private theorem keeps_other_output (seq : Sequence) (a b : Stage) (different : a ≠ b) :
    (code seq a).all (avoids (port seq b)) = Bool.true := by
  cases seq <;> cases a <;> cases b <;> first | exact (different rfl).elim | decide +kernel

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n words) :
    MemoryAs t r n words := fun i inside => (preserved M r i code frame s t ran.ran).trans (known i inside)

private theorem preserves_inputs {rest : Algebra Word} {seq : Sequence} {stage : Stage} {s t : State Word}
    (ran : Trace (backend rest) limits (code seq stage) s t) (before : Input s) : Input t :=
  ⟨keep ran (keeps_input seq stage .query) before.query,
    keep ran (keeps_input seq stage .key) before.key,
    keep ran (keeps_input seq stage .value) before.value,
    keep ran (keeps_input seq stage .upstream) before.gradient,
    keep ran (keeps_input seq stage .output) before.output⟩

private theorem layout (seq : Sequence) :
    code seq .query ++ (code seq .key ++ (code seq .value ++ (code seq .upstream ++ code seq .output))) =
      slice (offset seq .query) 25 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Input s) :
    ∃ t, Trace (backend rest) limits (slice (offset seq .query) 25) s t ∧ Output seq t := by
  obtain ⟨q, qRan, qWord⟩ := query_cast rest seq s input.query
  have atQ := preserves_inputs (rest := rest) (seq := seq) (stage := .query) qRan input
  obtain ⟨k, kRan, kWord⟩ := key_cast rest seq q atQ.key
  have atK := preserves_inputs (rest := rest) (seq := seq) (stage := .key) kRan atQ
  obtain ⟨v, vRan, vWord⟩ := zero_cast rest seq .value k atK.value
  have atV := preserves_inputs (rest := rest) (seq := seq) (stage := .value) vRan atK
  obtain ⟨g, gRan, gWord⟩ := upstream_cast rest seq v atV.gradient
  have atG := preserves_inputs (rest := rest) (seq := seq) (stage := .upstream) gRan atV
  obtain ⟨t, outRan, outWord⟩ := zero_cast rest seq .output g atG.output
  have keepQuery : WideHeads t (port seq .query) Bool.true :=
    keep outRan (keeps_other_output seq .output .query (by intro h; cases h))
      (keep gRan (keeps_other_output seq .upstream .query (by intro h; cases h))
        (keep vRan (keeps_other_output seq .value .query (by intro h; cases h))
          (keep kRan (keeps_other_output seq .key .query (by intro h; cases h)) qWord)))
  have keepKey : WideHeads t (port seq .key) Bool.false :=
    keep outRan (keeps_other_output seq .output .key (by intro h; cases h))
      (keep gRan (keeps_other_output seq .upstream .key (by intro h; cases h))
        (keep vRan (keeps_other_output seq .value .key (by intro h; cases h)) kWord))
  have keepValue := keep outRan (keeps_other_output seq .output .value (by intro h; cases h))
    (keep gRan (keeps_other_output seq .upstream .value (by intro h; cases h)) vWord)
  exact ⟨t, pin (qRan.concat (kRan.concat (vRan.concat (gRan.concat outRan)))) (layout seq),
    ⟨keepQuery, keepKey, keepValue,
      keep outRan (keeps_other_output seq .output .upstream (by intro h; cases h)) gWord, outWord⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateCasts

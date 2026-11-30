import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientCastPass
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateCastDonor

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_wgrad
open CandidateGradientFirstCasts (Stage inputRegion)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

abbrev offset := CandidateGradientCastPass.offset
abbrev port := CandidateGradientCastPass.port

private abbrev limits := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev candidate := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate.surfaceBody
private abbrev slice (offset count : Nat) := (candidate.drop offset).take count
private abbrev code (seq : Sequence) (stage : Stage) := slice (offset seq stage) 5

abbrev Heads (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 524288 (fun i => bf (headLane query (decide (i % 256 = 0))))

abbrev WideHeads (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 262144 (fun i => fp (headLane32 query (decide (i % 256 = 0))))

abbrev Zeros (s : State Word) (r : RegionName) :=
  MemoryAs s r 524288 (fun _ => bf plus16)

abbrev WideZeros (s : State Word) (seq : Sequence) (stage : Stage) :=
  MemoryAs s (port seq stage) 262144 (fun _ => fp zero32)

structure Input (s : State Word) : Prop where
  query : Heads s (inputRegion .query) Bool.true
  key : Heads s (inputRegion .key) Bool.false
  value : Zeros s (inputRegion .value)

structure Output (seq : Sequence) (s : State Word) : Prop where
  query : WideHeads s (port seq .query) Bool.true
  key : WideHeads s (port seq .key) Bool.false
  value : WideZeros s seq .value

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
    (word : Zeros s (inputRegion stage)) :
    ∃ t, Trace (backend rest) limits (code seq stage) s t ∧ WideZeros t seq stage := by
  cases seq
  · exact CandidateGradientFirstWords.zeros rest s stage word
  · apply CandidateGradientSecondWords.zeros rest s stage
    cases stage <;> exact word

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
    keep ran (keeps_input seq stage .value) before.value⟩

private theorem layout (seq : Sequence) :
    code seq .query ++ (code seq .key ++ code seq .value) =
      slice (offset seq .query) 15 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Input s) :
    ∃ t, Trace (backend rest) limits (slice (offset seq .query) 15) s t ∧ Output seq t := by
  obtain ⟨q, qRan, qWord⟩ := query_cast rest seq s input.query
  have atQ := preserves_inputs (rest := rest) (seq := seq) (stage := .query) qRan input
  obtain ⟨k, kRan, kWord⟩ := key_cast rest seq q atQ.key
  have atK := preserves_inputs (rest := rest) (seq := seq) (stage := .key) kRan atQ
  obtain ⟨v, vRan, vWord⟩ := zero_cast rest seq .value k atK.value
  have keepQuery : WideHeads v (port seq .query) Bool.true :=
    keep vRan (keeps_other_output seq .value .query (by intro h; cases h))
      (keep kRan (keeps_other_output seq .key .query (by intro h; cases h)) qWord)
  have keepKey : WideHeads v (port seq .key) Bool.false :=
    keep vRan (keeps_other_output seq .value .key (by intro h; cases h)) kWord
  exact ⟨v, pin (qRan.concat (kRan.concat vRan)) (layout seq), ⟨keepQuery, keepKey, vWord⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateCastDonor

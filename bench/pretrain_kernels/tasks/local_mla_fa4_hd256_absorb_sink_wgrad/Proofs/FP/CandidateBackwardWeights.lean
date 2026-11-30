import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientCastPass
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientNormalizeWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardWeights

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateGradientCastPass (port Output)
open CandidateGradientNormalizeWords (LogNormalizers MaskedScores probability)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

abbrev limits := WitnessInput.bounds
abbrev slice (offset count : Nat) := (Kernels.candidate.surfaceBody.drop offset).take count

def scoreStart : Sequence → Nat
  | .first => 481
  | .second => 590

def weightStart (seq : Sequence) : Nat := CandidateGradientNormalize.offset seq .subtract
def weightPort (seq : Sequence) : RegionName := CandidateGradientNormalize.output seq .exp

abbrev Weights (seq : Sequence) (s : State Word) :=
  MemoryAs s (weightPort seq) 131072 (fun i => fp (probability i))

theorem carry {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (trace : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n words) :
    MemoryAs t r n words := fun i inside => (preserved M r i code frame s t trace.ran).trans (known i inside)

theorem frameFor {code : List ComputeStmt} {ports : List RegionName} {r : RegionName}
    (checked : ports.all (fun p => code.all (avoids p)) = Bool.true) (member : r ∈ ports) :
    code.all (avoids r) = Bool.true := List.all_eq_true.mp checked r member

def castPorts (seq : Sequence) : List RegionName :=
  [port seq .query, port seq .key, port seq .value, port seq .upstream, port seq .output]

theorem carryCasts {M : Algebra Word} {code : List ComputeStmt} {s t : State Word} {seq : Sequence}
    (trace : Trace M limits code s t)
    (frame : (castPorts seq).all (fun r => code.all (avoids r)) = Bool.true)
    (known : Output seq s) : Output seq t :=
  ⟨carry trace (frameFor frame (by simp [castPorts])) known.query,
    carry trace (frameFor frame (by simp [castPorts])) known.key,
    carry trace (frameFor frame (by simp [castPorts])) known.value,
    carry trace (frameFor frame (by simp [castPorts])) known.gradient,
    carry trace (frameFor frame (by simp [castPorts])) known.output⟩

private theorem scores (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Output seq s) :
    ∃ t, Trace (backend rest) limits (slice (scoreStart seq) 26) s t ∧ MaskedScores t seq := by
  cases seq
  · exact CandidateGradientScores.first rest s input.query input.key
  · exact CandidateGradientScores.second rest s input.query input.key

private theorem source (seq : Sequence) :
    slice (scoreStart seq) 26 ++ slice (weightStart seq) 10 = slice (scoreStart seq) 36 := by
  cases seq <;> rfl

private theorem keep_normalizers (seq : Sequence) :
    (slice (scoreStart seq) 26).all (avoids "candidate_vcat_10") = Bool.true := by
  cases seq <;> decide +kernel

private theorem preserve_casts (seq : Sequence) :
    (castPorts seq).all (fun r => (slice (scoreStart seq) 36).all (avoids r)) = Bool.true := by
  cases seq <;> decide +kernel

theorem weights_form (seq : Sequence) (s : State Word) (words : Weights seq s) :
    MemoryAs s (weightPort seq) 131072 (fun i => fp (if !(causalOff i) then one32 else zero32)) := by
  intro i inside
  have read := words i inside
  unfold probability at read
  cases flag : causalOff i <;> simpa [flag] using read

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Output seq s)
    (normalizers : LogNormalizers s) :
    ∃ t, Trace (backend rest) limits (slice (scoreStart seq) 36) s t ∧ Weights seq t ∧ Output seq t := by
  obtain ⟨a, scoreTrace, scoreWords⟩ := scores rest seq s input
  obtain ⟨t, normTrace, weights⟩ := CandidateGradientNormalizeWords.execute rest a seq scoreWords
    (carry scoreTrace (keep_normalizers seq) normalizers)
  have ran := pin (scoreTrace.concat normTrace) (source seq)
  exact ⟨t, ran, weights, carryCasts ran (preserve_casts seq) input⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardWeights

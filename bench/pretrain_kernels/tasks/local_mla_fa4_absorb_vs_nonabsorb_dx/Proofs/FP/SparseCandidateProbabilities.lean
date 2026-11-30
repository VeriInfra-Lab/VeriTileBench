import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateAttentionExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowCandidateDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalizeWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_bf headLane32 newCausalWord candidateFirstScorePorts)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix covered)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_absorb_dx
open SparseOverflowWords (upstream projected)
open SparseOverflowCandidateDot (wideUpstream)
open CandidateScores (backend)
open CandidateGradientFirstCasts (outputRegion inputRegion address_fit widened)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 9000000
attribute [local irreducible] relabel

private abbrev donor := CandidatePair.donorBody
private abbrev slice (a : List ComputeStmt) (offset count : Nat) := (a.drop offset).take count
private abbrev zeros (s : State Word) (r : RegionName) (n : Nat) := MemoryAs s r n (fun _ => fp zero32)
private abbrev weights (s : State Word) := MemoryAs s "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i))
private abbrev gradient (s : State Word) := MemoryAs s "candidate_vto_copy_39" 131072 (fun i => fp (wideUpstream i))
private abbrev heads (s : State Word) (r : RegionName) (isQuery : Bool) :=
  MemoryAs s r 196608 (fun i => fp (headLane32 isQuery (decide (i % 192 = 0))))

structure Ready (s : State Word) : Prop where
  probabilities : weights s
  gradient : gradient s
  values : zeros s "candidate_vto_copy_38" 131072
  joined : zeros s "candidate_vto_copy_40" 131072
  query : heads s "candidate_vto_copy_36" Bool.true
  key : heads s "candidate_vto_copy_37" Bool.false

private theorem keep {M : Algebra Word} {limits : RegionName → Nat} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

private theorem score (rest : Algebra Word) (s : State Word)
    (query : heads s "candidate_vto_copy_36" Bool.true)
    (key : heads s "candidate_vto_copy_37" Bool.false) :
    ∃ t, Trace (backend rest) CandidatePair.former (slice donor 451 26) s t ∧
      MemoryAs t "candidate_vmasked_fill_6" 131072 (fun i => fp (newCausalWord i)) := by
  let names := CandidateGradientScoresSource.First.names
  have fits : ∀ r n, (r,n) ∈ candidateFirstScorePorts →
      n ≤ sourceBounds local_mla_fa4_nonabsorb_sink_fwd.ScoreSource.firstScoreNames
        CandidateGradientScoresSource.former r := covered (by decide +kernel)
  obtain ⟨t, ran, result, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution.firstScore
    (withKeyWidth (CandidateScores.argument rest)) _ (relabel names.symm s) fits
    (source_memory (names := names) (by decide +kernel) query)
    (source_memory (names := names) (by decide +kernel) key)
  exact ⟨relabel names t, CandidateGradientScoresSource.First.transfer (backend rest) s t ran,
    target_memory (names := names) (by decide +kernel) result⟩

private theorem widened_gradient (rest : Algebra Word) (s : State Word)
    (dy : MemoryAs s "candidate_vmm_8" 262144 (fun i => bf (projected i))) :
    ∃ t, Trace (backend rest) CandidatePair.former (slice donor 441 5) s t ∧ gradient t := by
  obtain ⟨t, ran, result⟩ := CandidateGradientFirstCasts.execute (backend rest) .upstream s
  refine ⟨t, ran, fun i bound => ?_⟩
  change t.mem (outputRegion .upstream) i = fp (wideUpstream i)
  rw [result i bound]
  dsimp only
  have word := dy _ (address_fit .upstream i)
  change s.mem (inputRegion .upstream) (CandidateGradientFirstCasts.address .upstream i) = _ at word
  rw [word]
  simp only [widened, read_bf]
  rfl

private theorem layout :
    slice donor 426 5 ++ (slice donor 431 5 ++ (slice donor 436 5 ++ (slice donor 441 5 ++
      (slice donor 446 5 ++ (slice donor 451 26 ++ slice donor 477 10))))) = slice donor 426 61 := rfl

private theorem compute (rest : Algebra Word) (s : State Word)
    (query : CandidateScores.Query s) (key : CandidateScores.Key s)
    (values : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16))
    (dy : MemoryAs s "candidate_vmm_8" 262144 (fun i => bf (projected i)))
    (out : MemoryAs s "candidate_vcat_5" 262144 (fun _ => bf plus16))
    (saved : CandidateGradientNormalizeWords.LogNormalizers s) :
    ∃ t, Trace (backend rest) CandidatePair.former (slice donor 426 61) s t ∧ Ready t := by
  obtain ⟨q, qRun, qWide⟩ := CandidateGradientFirstWords.heads rest s Bool.true query
  obtain ⟨k, kRun, kWide⟩ := CandidateGradientFirstWords.heads rest q Bool.false (keep qRun (by decide +kernel) key)
  have qk := qRun.concat kRun
  obtain ⟨v, vRun, vWide⟩ := CandidateGradientFirstWords.zeros rest k .value (keep qk (by decide +kernel) values)
  have qkv := qk.concat vRun
  obtain ⟨g, gRun, gWide⟩ := widened_gradient rest v (keep qkv (by decide +kernel) dy)
  have beforeOut := qkv.concat gRun
  obtain ⟨o, oRun, oWide⟩ := CandidateGradientFirstWords.zeros rest g .output (keep beforeOut (by decide +kernel) out)
  have qTail := kRun.concat (vRun.concat (gRun.concat oRun))
  have kTail := vRun.concat (gRun.concat oRun)
  have qWord := keep qTail (by decide +kernel) qWide
  have kWord := keep kTail (by decide +kernel) kWide
  obtain ⟨a, logits, masked⟩ := score rest o qWord kWord
  obtain ⟨t, prob, p⟩ := CandidateGradientNormalizeWords.execute rest a .first masked
    (keep ((beforeOut.concat oRun).concat logits) (by decide +kernel) saved)
  have last := logits.concat prob
  exact ⟨t, pin (qRun.concat (kRun.concat (vRun.concat (gRun.concat (oRun.concat last))))) layout,
    ⟨p, keep (oRun.concat last) (by decide +kernel) gWide, keep (gRun.concat (oRun.concat last)) (by decide +kernel) vWide,
      keep last (by decide +kernel) oWide, keep last (by decide +kernel) qWord, keep last (by decide +kernel) kWord⟩⟩

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (upstream i))) :
    ∃ t, Trace (backend rest) local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds
      (CandidatePair.targetBody.take 487) s t ∧ Ready t := by
  obtain ⟨a, front, saved⟩ := SparseCandidateAttentionExecution.candidate rest s input dy
  let names := CandidatePair.names
  obtain ⟨t, ran, result⟩ := compute rest (relabel names.symm a)
    (source_memory (names := names) (by decide +kernel) saved.query)
    (source_memory (names := names) (by decide +kernel) saved.key)
    (source_memory (names := names) (by decide +kernel) saved.values)
    (source_memory (names := names) (by decide +kernel) saved.upstream)
    (source_memory (names := names) (by decide +kernel) saved.joinedValues)
    (source_memory (names := names) (by decide +kernel) (CandidateGradientNormalizeWords.normalizers a saved.normalizers))
  have actual := SparseTraceSlice.transfer (backend rest) CandidatePair.correspondence (CandidatePair.bounded _) 426 61 a t ran
  exact ⟨relabel names t, concatenate_prefix (body := CandidatePair.targetBody) (offset := 426) (count := 61) front actual,
    ⟨target_memory (names := names) (by decide +kernel) result.probabilities,
      target_memory (names := names) (by decide +kernel) result.gradient,
      target_memory (names := names) (by decide +kernel) result.values,
      target_memory (names := names) (by decide +kernel) result.joined,
      target_memory (names := names) (by decide +kernel) result.query,
      target_memory (names := names) (by decide +kernel) result.key⟩⟩

#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateProbabilities

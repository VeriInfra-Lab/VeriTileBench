import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateRows
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScoreAdjointTileWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateFirstAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_absorb_dx
open CandidateScores (backend)
open SparseOverflowCandidateDot (wideUpstream valueWord)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 12000000
attribute [local irreducible] relabel

private abbrev donor := CandidatePair.donorBody
private abbrev target := CandidatePair.targetBody
private abbrev slice (a : List ComputeStmt) (offset count : Nat) := (a.drop offset).take count
private abbrev zeros (s : State Word) (r : RegionName) := MemoryAs s r 196608 (fun _ => bf plus16)
private theorem keep {M : Algebra Word} {limits : RegionName → Nat} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

private theorem keepReady {rest : Algebra Word} {s t : State Word}
    (rows : Trace (backend rest) CandidatePair.limits (slice target 487 11) s t)
    (prior : SparseCandidateProbabilities.Ready s) : SparseCandidateProbabilities.Ready t :=
  ⟨keep rows (by decide +kernel) prior.probabilities, keep rows (by decide +kernel) prior.gradient,
    keep rows (by decide +kernel) prior.values, keep rows (by decide +kernel) prior.joined,
    keep rows (by decide +kernel) prior.query, keep rows (by decide +kernel) prior.key⟩

private theorem layout : slice donor 498 4 ++ (slice donor 502 5 ++ slice donor 507 5) = slice donor 498 14 := rfl

private theorem delta (rest : Algebra Word) (s : State Word) (input : SparseCandidateProbabilities.Ready s)
    (rows : MemoryAs s "candidate_vsum_1" 1024 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) CandidatePair.former (slice donor 498 14) s t ∧ CandidateDeltas.Delta .first t := by
  have products : CandidateScoreAdjointTileWords.Products s := by
    intro i j hi hj
    rw [input.gradient i hi, input.values j hj, read_fp, read_fp]
    unfold wideUpstream SparseOverflowWords.projected
    split <;> decide +kernel
  obtain ⟨a, matrix, dScores⟩ := CandidateScoreAdjointTileWords.execute rest CandidatePair.former s products
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dot := pin matrix CandidateScoreAdjointTile.source
  obtain ⟨b, sub, diff⟩ := CandidateGradientDerivativeWords.subtract rest a .first dScores
    (keep dot (by decide +kernel) rows)
  have p := keep (dot.concat sub) (by decide +kernel) input.probabilities
  have active : MemoryAs b (CandidateGradientDerivative.input .first .multiply) 131072
      (fun i => fp (if !(causalOff i) then one32 else zero32)) := by
    have same (i : Nat) : (if !(causalOff i) then one32 else zero32) =
        CandidateGradientNormalizeWords.probability i := by
      cases h : causalOff i <;> simp [CandidateGradientNormalizeWords.probability, h]
    simpa only [same] using p
  obtain ⟨t, scale, ds⟩ := CandidateGradientDerivativeWords.multiply rest b .first (fun i => !(causalOff i)) active diff
  exact ⟨t, pin (dot.concat (sub.concat scale)) layout, ds⟩

private theorem head_layout : (slice donor 512 4 ++ (slice donor 516 5 ++ slice donor 521 5)) ++
    (slice donor 526 4 ++ (slice donor 530 5 ++ slice donor 535 5)) = slice donor 512 28 := rfl

private theorem heads (rest : Algebra Word) (s : State Word)
    (query : CandidateGradientCastPass.WideHeads s "candidate_vto_copy_36" Bool.true)
    (key : CandidateGradientCastPass.WideHeads s "candidate_vto_copy_37" Bool.false)
    (dScores : CandidateDeltas.Delta .first s) :
    ∃ t, Trace (backend rest) CandidatePair.former (slice donor 512 28) s t ∧
      zeros t "candidate_vto_copy_41" ∧ zeros t "candidate_vto_copy_42" := by
  obtain ⟨a, qDot, q32⟩ := CandidateInputAdjoint.QueryPass.execute rest .first s dScores key
  obtain ⟨b, qScale, scaledQ⟩ := CandidateAdjointNarrow.execute rest .first .queryScale a q32
  obtain ⟨c, qCast, q⟩ := CandidateAdjointNarrow.execute rest .first .query b scaledQ
  have qRun := qDot.concat (qScale.concat qCast)
  obtain ⟨d, kDot, k32⟩ := CandidateInputAdjoint.KeyPass.execute rest .first c
    (keep qRun (by decide +kernel) dScores) (keep qRun (by decide +kernel) query)
  obtain ⟨e, kScale, scaledK⟩ := CandidateAdjointNarrow.execute rest .first .keyScale d k32
  obtain ⟨t, kCast, k⟩ := CandidateAdjointNarrow.execute rest .first .key e scaledK
  have kRun := kDot.concat (kScale.concat kCast)
  exact ⟨t, pin (qRun.concat kRun) head_layout, keep kRun (by decide +kernel) q, k⟩

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) CandidatePair.limits (target.take 544) s t ∧
      zeros t "candidate_vto_copy_41" ∧ zeros t "candidate_vto_copy_42" ∧
      MemoryAs t "candidate_vbmm_14" 131072 (fun i => fp (valueWord i)) := by
  obtain ⟨a, start, ready⟩ := SparseCandidateProbabilities.candidate rest s input dy
  obtain ⟨b, rowRun, sums⟩ := SparseCandidateRows.from_gradient rest a ready
  have before := keepReady rowRun ready
  let names := CandidatePair.names
  let seed := relabel names.symm b
  have seedReady : SparseCandidateProbabilities.Ready seed :=
    ⟨source_memory (names := names) (by decide +kernel) before.probabilities,
      source_memory (names := names) (by decide +kernel) before.gradient,
      source_memory (names := names) (by decide +kernel) before.values,
      source_memory (names := names) (by decide +kernel) before.joined,
      source_memory (names := names) (by decide +kernel) before.query,
      source_memory (names := names) (by decide +kernel) before.key⟩
  obtain ⟨c, dsRun, ds⟩ := delta rest seed seedReady (source_memory (names := names) (by decide +kernel) sums)
  obtain ⟨v, headRun, q, k⟩ := heads rest c (keep dsRun (by decide +kernel) seedReady.query)
    (keep dsRun (by decide +kernel) seedReady.key) ds
  have interval : slice donor 498 14 ++ slice donor 512 28 = slice donor 498 42 := rfl
  have through := SparseTraceSlice.transfer (backend rest) CandidatePair.correspondence (CandidatePair.bounded _)
    498 42 b v (pin (dsRun.concat headRun) interval)
  obtain ⟨t, valueRun, values⟩ := SparseOverflowCandidateDot.actual rest _
    (keep through (by decide +kernel) before.probabilities) (keep through (by decide +kernel) before.gradient)
  have first := concatenate_prefix (body := target) (offset := 487) (count := 11) start rowRun
  have second := concatenate_prefix (body := target) (offset := 498) (count := 42) first through
  exact ⟨t, concatenate_prefix (body := target) (offset := 540) (count := 4) second valueRun,
    keep valueRun (by decide +kernel) (target_memory (names := names) (by decide +kernel) q),
    keep valueRun (by decide +kernel) (target_memory (names := names) (by decide +kernel) k), values⟩

#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateFirstAdjoint

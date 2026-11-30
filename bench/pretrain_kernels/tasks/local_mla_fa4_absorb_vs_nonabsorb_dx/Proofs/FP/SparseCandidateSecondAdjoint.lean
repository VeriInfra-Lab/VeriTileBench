import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowCandidateCast

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateSecondAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_absorb_dx
open CandidateScores (backend)
open SparseOverflowWords (upstream projected)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 12000000
attribute [local irreducible] relabel

private abbrev donor := CandidatePair.donorBody
private abbrev target := CandidatePair.targetBody
private abbrev slice (b : List ComputeStmt) (offset count : Nat) := (b.drop offset).take count
private theorem keep {M : Algebra Word} {limits : RegionName → Nat} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

private theorem later_upstream (rest : Algebra Word) (s : State Word)
    (dy : MemoryAs s "candidate_vmm_8" 262144 (fun i => bf (projected i))) :
    ∃ t, Trace (backend rest) CandidatePair.former (slice donor 564 5) s t ∧
      CandidateGradientCastPass.WideZeros t .second .upstream := by
  obtain ⟨t, ran, cells⟩ := CandidateGradientSecondCasts.execute (backend rest) .upstream s
  refine ⟨t, ran, fun i live => ?_⟩
  change t.mem (CandidateGradientSecondCasts.outputRegion .upstream) i = fp zero32
  rw [cells i live]
  dsimp only
  let address := CandidateGradientSecondCasts.address .upstream i
  have read := dy address (CandidateGradientSecondCasts.address_fit .upstream i)
  have above : 131072 ≤ address := by dsimp [address,CandidateGradientSecondCasts.address]; omega
  have blank : projected address = plus16 := if_neg (by omega)
  change s.mem (CandidateGradientSecondCasts.inputRegion .upstream) address = bf (projected address) at read
  rw [blank] at read
  rw [read]
  exact congrArg fp (show FP.cast .fp32 .ieeeValue plus16 = zero32 by decide +kernel)

private theorem cast_layout : slice donor 549 5 ++ (slice donor 554 5 ++
    (slice donor 559 5 ++ (slice donor 564 5 ++ slice donor 569 5))) = slice donor 549 25 := rfl

private theorem casts (rest : Algebra Word) (s : State Word) (input : SparseCandidateAttentionExecution.Ready s) :
    ∃ t, Trace (backend rest) CandidatePair.former (slice donor 549 25) s t ∧
      CandidateGradientCastPass.Output .second t := by
  obtain ⟨q, qRun, qWide⟩ := CandidateGradientSecondWords.heads rest s Bool.true input.query
  obtain ⟨k, kRun, kWide⟩ := CandidateGradientSecondWords.heads rest q Bool.false (keep qRun (by decide +kernel) input.key)
  have qk := qRun.concat kRun
  obtain ⟨v, vRun, vWide⟩ := CandidateGradientSecondWords.zeros rest k .value (keep qk (by decide +kernel) input.values)
  have qkv := qk.concat vRun
  obtain ⟨g, gRun, gWide⟩ := later_upstream rest v (keep qkv (by decide +kernel) input.upstream)
  obtain ⟨t, outRun, outWide⟩ := CandidateGradientSecondWords.zeros rest g .output
    (keep (qkv.concat gRun) (by decide +kernel) input.joinedValues)
  have vTail := gRun.concat outRun
  have kTail := vRun.concat vTail
  exact ⟨t, pin (qRun.concat (kRun.concat kTail)) cast_layout,
    ⟨keep (kRun.concat kTail) (by decide +kernel) qWide, keep kTail (by decide +kernel) kWide,
      keep vTail (by decide +kernel) vWide, keep outRun (by decide +kernel) gWide, outWide⟩⟩

private theorem layout : slice donor 549 25 ++ (slice donor 574 61 ++ slice donor 635 37) = slice donor 549 123 := rfl

structure Ready (s : State Word) : Prop where
  earlier : SparseOverflowCandidateCast.Ready s
  later : CandidateInputAdjoint.Ready .second s

theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (upstream i))) :
    ∃ t, Trace (backend rest) CandidatePair.limits (target.take 672) s t ∧ Ready t := by
  obtain ⟨p, front, first⟩ := SparseOverflowCandidateCast.candidate rest s input dy
  let names := CandidatePair.names
  let seed := relabel names.symm p
  have saved : SparseCandidateAttentionExecution.Ready seed :=
    ⟨source_memory (names := names) (by decide +kernel) first.saved.query,
      source_memory (names := names) (by decide +kernel) first.saved.key,
      source_memory (names := names) (by decide +kernel) first.saved.upstream,
      source_memory (names := names) (by decide +kernel) first.saved.values,
      source_memory (names := names) (by decide +kernel) first.saved.joinedValues,
      source_memory (names := names) (by decide +kernel) first.saved.normalizers,
      source_memory (names := names) (by decide +kernel) first.saved.latent⟩
  obtain ⟨a, cast, packed⟩ := casts rest seed saved
  obtain ⟨b, score, ds, prob, packed'⟩ := CandidateDeltas.execute rest .second a packed
    (keep cast (by decide +kernel) (CandidateGradientNormalizeWords.normalizers _ saved.normalizers))
  obtain ⟨c, adj, second⟩ := CandidateInputAdjoint.execute rest .second b packed' ds prob
  have actual := SparseTraceSlice.transfer (backend rest) CandidatePair.correspondence (CandidatePair.bounded _) 549 123 p c
    (pin (cast.concat (score.concat adj)) layout)
  refine ⟨relabel names c, concatenate_prefix (body := target) (offset := 549) (count := 123) front actual,
    ⟨⟨⟨keep actual (by decide +kernel) first.saved.query, keep actual (by decide +kernel) first.saved.key,
        keep actual (by decide +kernel) first.saved.upstream, keep actual (by decide +kernel) first.saved.values,
        keep actual (by decide +kernel) first.saved.joinedValues, keep actual (by decide +kernel) first.saved.normalizers,
        keep actual (by decide +kernel) first.saved.latent⟩, keep actual (by decide +kernel) first.query,
        keep actual (by decide +kernel) first.key, keep actual (by decide +kernel) first.value⟩,
      ⟨?_, ?_, ?_⟩⟩⟩
  · exact target_memory (names := names) (by decide +kernel) second.query
  · exact target_memory (names := names) (by decide +kernel) second.key
  · exact target_memory (names := names) (by decide +kernel) second.value

#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseCandidateSecondAdjoint

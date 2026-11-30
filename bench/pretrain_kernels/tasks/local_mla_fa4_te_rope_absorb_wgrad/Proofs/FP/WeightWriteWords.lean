import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateExecution
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightWriteWords
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_wgrad
open local_mla_fa4_absorb_wgrad.CandidateJoinSource (targetBody limits slice names)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 15000000
private abbrev body := local_mla_fa4_absorb_wgrad.Kernels.candidate.surfaceBody
private abbrev part (i n : Nat) := (body.drop i).take n
attribute [local irreducible] relabel in
private theorem join_key (rest : Algebra Word) (s : State Word)
    (first : CandidateBackwardPhase.Ready .first s) (second : CandidateBackwardPhase.Ready .second s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 644 5) s t ∧
      MemoryAs t "candidate_vcat_8" 393216 (fun _ => bf plus16) := by
  obtain ⟨t, ran, found⟩ := local_mla_fa4_absorb_dx.CandidateGradientJoin.execute rest .key (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) first.key)
    (source_memory (names := names) (by decide +kernel) second.key)
  exact ⟨relabel names t, CandidateJoinSource.Key.transport (backend rest) s t ran,
    target_memory (names := names) (by decide +kernel) found⟩

attribute [local irreducible] relabel in
private theorem join_value (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s (CandidateBackwardPhase.valuePort .first) 131072 (fun _ => bf plus16))
    (second : MemoryAs s (CandidateBackwardPhase.valuePort .second) 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 649 5) s t ∧
      MemoryAs t "candidate_vcat_9" 262144 (fun _ => bf plus16) := by
  obtain ⟨t, ran, found⟩ := local_mla_fa4_absorb_dx.CandidateGradientJoin.execute rest .value (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) first)
    (source_memory (names := names) (by decide +kernel) second)
  exact ⟨relabel names t, CandidateJoinSource.Value.transport (backend rest) s t ran,
    target_memory (names := names) (by decide +kernel) found⟩

private theorem layout :
    part 654 4 ++ (part 658 4 ++ (part 662 5 ++ part 667 4)) = body.drop 654 := rfl

attribute [local irreducible] local_mla_fa4_absorb_wgrad.Kernels.candidate in
private theorem finish (rest : Algebra Word) (s : State Word) (ready : CandidateBackward.Ready s) :
    ∃ t, Trace (backend rest) limits (body.drop 654) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, keyRun, key⟩ := CandidateWeightTileWords.execute rest .key s ready.key ready.latentKey
  obtain ⟨b, valueRun, value⟩ := CandidateWeightTileWords.execute rest .value a
    (keep keyRun (by decide +kernel) ready.value) (keep keyRun (by decide +kernel) ready.latentKey)
  obtain ⟨c, pack, packed⟩ := CandidateWeightPack.execute rest b
    (keep valueRun (by decide +kernel) key) value
  obtain ⟨t, store, word⟩ := CandidateGradientOutputStore.execute (backend rest) c plus16 (packed 0 (by decide))
  exact ⟨t, pin (keyRun.concat (valueRun.concat (pack.concat store))) layout, word⟩


theorem execute (rest : Algebra Word) (s : State Word)
    (l : CandidateBackwardPhase.Ready .first s) (r : CandidateBackwardPhase.Ready .second s)
    (latent : MemoryAs s "candidate_vto_copy_20" 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)) :
    ∃ t, Trace (backend rest) limits (part 644 27) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, kr, keys⟩ := join_key rest s l r
  obtain ⟨b, vr, values⟩ := join_value rest a (keep kr (by decide +kernel) l.value) (keep kr (by decide +kernel) r.value)
  obtain ⟨t, tailRun, out⟩ := finish rest b ⟨keep vr (by decide +kernel) keys, values,
    keep (kr.concat vr) (by decide +kernel) latent⟩
  exact ⟨t, pin (kr.concat (vr.concat tailRun)) (by rfl), out⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightWriteWords

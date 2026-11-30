import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateScoreTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateProbabilityWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.SecondSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateUpstreamSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateScorePrefixes

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateProbabilityTail

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_nonabsorb_wgrad
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding model bounds
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (covered concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability)
open CandidateProbabilityWords (query key narrowed)
open CandidateFrontSource (donorBody targetBody slice former limits names)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000

abbrev Probability (s : State Word) (r : RegionName) :=
  MemoryAs s r 131072 (fun i => fp (probability (query i) (key i)))

private abbrev configuration (rest : Algebra Word) := projectionRest (literalRest rest)

private theorem first_layout :
    (widthCandidate61 131072).surfaceBody ++ (widthCandidate62 131072).surfaceBody =
      slice donorBody 310 16 := rfl

private theorem second_layout :
    (widthCandidate72 131072).surfaceBody ++ (widthCandidate73 131072).surfaceBody =
      slice donorBody 366 16 := rfl

attribute [local irreducible] runCandidate61 runCandidate62 in
private theorem first_normalize (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i))) :
    ∃ t, Trace (model rest) former (slice donorBody 310 16) s t ∧
      Probability t "candidate_vsoftmax" ∧ MemoryAs t "candidate_vto_copy_22" 131072 narrowed := by
  let cfg := configuration rest
  let machine := witnessRest cfg
  let a := (runCandidate61 machine 131072 s).val
  let t := (runCandidate62 machine 131072 a).val
  have known := CandidateProbabilityWords.first_words cfg 131072 s scores
  have reduce : Trace (model rest) former (widthCandidate61 131072).surfaceBody s a :=
    ⟨(runCandidate61 machine 131072 s).property,
     safeCandidate61 machine 131072 s former (by decide +kernel) (by decide) (by decide +kernel)⟩
  have copy : Trace (model rest) former (widthCandidate62 131072).surfaceBody a t :=
    ⟨(runCandidate62 machine 131072 a).property,
     safeCandidate62 machine 131072 a former (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t, pin (reduce.concat copy) first_layout, keep copy (by decide +kernel) known,
    CandidateProbabilityWords.first_narrowed machine 131072 a (by decide) known⟩

attribute [local irreducible] runCandidate72 runCandidate73 in
private theorem second_normalize (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i))) :
    ∃ t, Trace (model rest) former (slice donorBody 366 16) s t ∧
      Probability t "candidate_vsoftmax_1" ∧ MemoryAs t "candidate_vto_copy_25" 131072 narrowed := by
  let cfg := configuration rest
  let machine := witnessRest cfg
  let a := (runCandidate72 machine 131072 s).val
  let t := (runCandidate73 machine 131072 a).val
  have known := CandidateProbabilityWords.second_words cfg 131072 s scores
  have reduce : Trace (model rest) former (widthCandidate72 131072).surfaceBody s a :=
    ⟨(runCandidate72 machine 131072 s).property,
     safeCandidate72 machine 131072 s former (by decide +kernel) (by decide) (by decide +kernel)⟩
  have copy : Trace (model rest) former (widthCandidate73 131072).surfaceBody a t :=
    ⟨(runCandidate73 machine 131072 a).property,
     safeCandidate73 machine 131072 a former (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t, pin (reduce.concat copy) second_layout, keep copy (by decide +kernel) known,
    CandidateProbabilityWords.second_narrowed machine 131072 a (by decide) known⟩

private theorem dot_fits : ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ former r :=
  covered (by decide +kernel)

private theorem score_fits : ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ former r :=
  covered (by decide +kernel)

private theorem full_second_layout :
    (candidate64.surfaceBody ++ (candidate65.surfaceBody ++ candidate66.surfaceBody)) ++
      ((candidate67.surfaceBody ++ candidate68.surfaceBody ++ candidate69.surfaceBody ++
        candidate70.surfaceBody ++ candidate71.surfaceBody) ++ slice donorBody 366 16) =
      slice donorBody 330 52 := rfl

attribute [local irreducible] runCandidate64 runCandidate65 in
private theorem second (rest : Algebra Word) (s : State Word)
    (queries : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))) :
    ∃ t, Trace (model rest) former (slice donorBody 330 52) s t ∧
      Probability t "candidate_vsoftmax_1" ∧ MemoryAs t "candidate_vto_copy_25" 131072 narrowed ∧
      MemoryAs t "candidate_vto_copy_23" 196608 (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_24" 196608 (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0)))) := by
  let cfg := configuration rest
  let machine := witnessRest cfg
  obtain ⟨a, dots, dotWords, _⟩ := candidateSecondHeadDot cfg former dot_fits s queries keys
  have rearranged : Trace (model rest) former
      (candidate64.surfaceBody ++ (candidate65.surfaceBody ++ candidate66.surfaceBody)) s a := by
    simpa only [List.append_assoc] using dots
  obtain ⟨q, cast, partialDot⟩ := split rearranged
  let measured := runCandidate64 machine 196608 s
  have same : measured.val = q := Option.some.inj
    ((show run (model rest) candidate64.surfaceBody s = some measured.val by
      rw [← widthCandidate64_exact]
      exact measured.property).symm.trans cast.ran)
  have queryWords := stageWordsCandidate64 machine 196608 s (Nat.le_refl _) queries
  obtain ⟨k, keyCast, lastDot⟩ := split partialDot
  let keyMeasured := runCandidate65 machine 196608 q
  have keyState : keyMeasured.val = k := Option.some.inj
    ((show run (model rest) candidate65.surfaceBody q = some keyMeasured.val by
      rw [← widthCandidate65_exact]
      exact keyMeasured.property).symm.trans keyCast.ran)
  have keyWords := stageWordsCandidate65 machine 196608 q (Nat.le_refl _)
    (keep cast (by decide +kernel) keys)
  obtain ⟨b, scoreRun, masked, _⟩ := candidateSecondScore cfg former score_fits a dotWords
  obtain ⟨t, normalized, probabilities, narrowed⟩ := second_normalize rest b masked
  exact ⟨t, pin (rearranged.concat (scoreRun.concat normalized)) full_second_layout, probabilities, narrowed,
    keep (partialDot.concat (scoreRun.concat normalized)) (by decide +kernel) (same ▸ queryWords),
    keep (lastDot.concat (scoreRun.concat normalized)) (by decide +kernel) (keyState ▸ keyWords)⟩

structure Ready (s : State Word) : Prop where
  earlier : Probability s "candidate_vsoftmax"
  later : Probability s "candidate_vsoftmax_1"
  earlierWeights : MemoryAs s "candidate_vto_copy_23" 131072 narrowed
  laterWeights : MemoryAs s "candidate_vto_copy_26" 131072 narrowed
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  upstream : MemoryAs s "candidate_vmm_4" 262144 (fun _ => bf plus16)
  firstQuery : MemoryAs s "candidate_vto_copy_21" 196608
    (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))
  secondQuery : MemoryAs s "candidate_vto_copy_24" 196608
    (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))
  firstKey : MemoryAs s "candidate_vto_copy_22" 196608
    (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))
  secondKey : MemoryAs s "candidate_vto_copy_25" 196608
    (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))
  queryRaw : MemoryAs s "candidate_vto_copy_17" 65536 (fun _ => fp sixteen32)
  keyRaw : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => fp sixteen32)
  queryInverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyInverse : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)
  normalizedKey : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => bf one16)

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (saved : CandidateScoreTail.Ready s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (slice targetBody 310 76) s t ∧ Ready t := by
  let M := model rest
  obtain ⟨b, first, early, earlyWeights⟩ := first_normalize rest (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) saved.scores)
  let c := relabel names b
  have firstRun := CandidateFrontSource.FirstSoftmax.transport M s b first
  obtain ⟨d, last, late, lateWeights, widened, widenedKey⟩ := second rest (relabel names.symm c)
    (source_memory (names := names) (by decide +kernel) (keep firstRun (by decide +kernel) saved.query))
    (source_memory (names := names) (by decide +kernel) (keep firstRun (by decide +kernel) saved.keys))
  let e := relabel names d
  have secondRun := CandidateFrontSource.SecondSoftmax.transport M c d last
  have normalized := firstRun.concat secondRun
  let up := CandidateUpstreamSource.names
  obtain ⟨f, projection, values⟩ := local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientProjection.execute
    rest (relabel up.symm e)
    (source_memory (names := up) (by decide +kernel) (keep normalized (by decide +kernel) gradient))
    (source_memory (names := up) (by decide +kernel) (keep normalized (by decide +kernel) saved.outputWeights))
  have projected := CandidateUpstreamSource.Projection.transport M e f projection
  have actual := local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix.next 310 16 52 firstRun secondRun
  have actual := local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix.next 310 68 8 actual projected
  exact ⟨relabel up f, actual,
    ⟨keep (secondRun.concat projected) (by decide +kernel) (target_memory (names := names) (by decide +kernel) early),
     keep projected (by decide +kernel) (target_memory (names := names) (by decide +kernel) late),
     keep (secondRun.concat projected) (by decide +kernel)
       (target_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel) earlyWeights),
     keep projected (by decide +kernel)
       (target_memory (names := names) (source := "candidate_vto_copy_25") (by decide +kernel) lateWeights),
     keep (normalized.concat projected) (by decide +kernel) saved.values,
     target_memory (names := up) (by decide +kernel) values,
     keep (normalized.concat projected) (by decide +kernel) saved.firstQuery,
     keep projected (by decide +kernel)
       (target_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) widened),
     keep (normalized.concat projected) (by decide +kernel) saved.firstKey,
     keep projected (by decide +kernel)
       (target_memory (names := names) (source := "candidate_vto_copy_24") (by decide +kernel) widenedKey),
     keep (normalized.concat projected) (by decide +kernel) saved.queryRaw,
     keep (normalized.concat projected) (by decide +kernel) saved.keyRaw,
     keep (normalized.concat projected) (by decide +kernel) saved.queryInverse,
     keep (normalized.concat projected) (by decide +kernel) saved.keyInverse,
     keep (normalized.concat projected) (by decide +kernel) saved.normalizedKey⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateProbabilityTail

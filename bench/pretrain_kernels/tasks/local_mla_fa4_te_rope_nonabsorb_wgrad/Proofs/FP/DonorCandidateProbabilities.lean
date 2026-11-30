import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardScoreDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateProbabilityWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateFrontSource.SecondSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateUpstreamSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateScorePrefixes

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateProbabilities

open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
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
open StandardPack (Head16 Head32 keep16 keep32)
open DonorCandidateScores (at_query at_wide)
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

private theorem second (rest : Algebra Word) (s : State Word)
    (queries : Head16 s "candidate_vcat_2" 393216 Bool.true)
    (keys : Head16 s "candidate_vcat_3" 393216 Bool.false) :
    ∃ t, Trace (model rest) former (slice donorBody 330 52) s t ∧
      Probability t "candidate_vsoftmax_1" ∧ MemoryAs t "candidate_vto_copy_25" 131072 narrowed ∧
      Head32 t "candidate_vto_copy_23" 196608 Bool.true := by
  let cfg := configuration rest
  let machine := witnessRest cfg
  obtain ⟨q, castQ, wideQ⟩ := StandardWiden.stage_64 machine former s queries (by decide +kernel) (by decide +kernel)
  obtain ⟨k, castK, wideK⟩ := StandardWiden.stage_65 machine former q
    (keep16 castQ (by decide +kernel) keys) (by decide +kernel) (by decide +kernel)
  obtain ⟨a, dot, _, dotWords⟩ := StandardScoreDot.run66 machine former k
    (keep32 castK (by decide +kernel) wideQ) wideK (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, scoreRun, masked, _⟩ := candidateSecondScore cfg former score_fits a dotWords
  obtain ⟨t, normalized, probabilities, narrowed⟩ := second_normalize rest b masked
  exact ⟨t, pin ((castQ.concat (castK.concat dot)).concat (scoreRun.concat normalized)) full_second_layout,
    probabilities, narrowed, keep32 (castK.concat (dot.concat (scoreRun.concat normalized))) (by decide +kernel) wideQ⟩

structure Scores (s : State Word) : Prop where
  scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i))
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  query : Head16 s "candidate_vcat_2" 393216 Bool.true
  keys : Head16 s "candidate_vcat_3" 393216 Bool.false
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  normalizedKey : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => bf one16)
  firstQuery : Head32 s "candidate_vto_copy_21" 196608 Bool.true

structure Ready (s : State Word) : Prop where
  earlier : Probability s "candidate_vsoftmax"
  later : Probability s "candidate_vsoftmax_1"
  earlierWeights : MemoryAs s "candidate_vto_copy_23" 131072 narrowed
  laterWeights : MemoryAs s "candidate_vto_copy_26" 131072 narrowed
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  upstream : MemoryAs s "candidate_vmm_4" 262144 (fun _ => bf plus16)
  firstQuery : Head32 s "candidate_vto_copy_21" 196608 Bool.true
  secondQuery : Head32 s "candidate_vto_copy_24" 196608 Bool.true
  normalizedKey : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => bf one16)

private theorem front_layout : (targetBody.drop 310).take 16 ++
    ((targetBody.drop 326).take 52 ++ (targetBody.drop 378).take 8) =
    (targetBody.drop 310).take 76 := rfl

attribute [local irreducible] local_mla_fa4_nonabsorb_wgrad.Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (a : State Word) (saved : Scores a)
    (gradient : MemoryAs a "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits ((targetBody.drop 310).take 76) a t ∧
      Ready t := by
  let M := model rest
  obtain ⟨b, first, early, earlyWeights⟩ := first_normalize rest (relabel names.symm a)
    (source_memory (names := names) (by decide +kernel) saved.scores)
  let c := relabel names b
  have firstRun := CandidateFrontSource.FirstSoftmax.transport M a b first
  obtain ⟨d, last, late, lateWeights, widened⟩ := second rest (relabel names.symm c)
    (at_query (m := names.symm) (by decide +kernel) (keep16 firstRun (by decide +kernel) saved.query))
    (at_query (m := names.symm) (by decide +kernel) (keep16 firstRun (by decide +kernel) saved.keys))
  let e := relabel names d
  have secondRun := CandidateFrontSource.SecondSoftmax.transport M c d last
  have normalized := firstRun.concat secondRun
  let up := CandidateUpstreamSource.names
  obtain ⟨f, projection, values⟩ := local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientProjection.execute
    rest (relabel up.symm e)
    (source_memory (names := up) (by decide +kernel) (keep normalized (by decide +kernel) gradient))
    (source_memory (names := up) (by decide +kernel) (keep normalized (by decide +kernel) saved.outputWeights))
  have projected := CandidateUpstreamSource.Projection.transport M e f projection
  exact ⟨relabel up f, pin (firstRun.concat (secondRun.concat projected)) front_layout,
    ⟨keep (secondRun.concat projected) (by decide +kernel) (target_memory (names := names) (by decide +kernel) early),
     keep projected (by decide +kernel) (target_memory (names := names) (by decide +kernel) late),
     keep (secondRun.concat projected) (by decide +kernel)
       (target_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel) earlyWeights),
     keep projected (by decide +kernel)
       (target_memory (names := names) (source := "candidate_vto_copy_25") (by decide +kernel) lateWeights),
     keep (normalized.concat projected) (by decide +kernel) saved.values,
     target_memory (names := up) (by decide +kernel) values,
     keep32 (normalized.concat projected) (by decide +kernel) saved.firstQuery,
     keep32 projected (by decide +kernel)
       (at_wide (m := names) (by decide +kernel) widened),
     keep (normalized.concat projected) (by decide +kernel) saved.normalizedKey⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateProbabilities

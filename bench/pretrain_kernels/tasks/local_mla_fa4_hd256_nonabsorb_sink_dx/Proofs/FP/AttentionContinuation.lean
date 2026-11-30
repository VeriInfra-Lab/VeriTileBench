import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SecondScoreInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateSecondScoreDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.SecondSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.UpstreamProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateProbabilityCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.AttentionContinuation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 headLane32 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateProbabilityCasts (Weights)
open CandidateFrontSource (donorBody slice limits names)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

private abbrev body := Kernels.candidate.surfaceBody

private theorem keep {M : Algebra Word} {program : List ComputeStmt} {s t : State Word}
    {region : RegionName} {n : Nat} {words : Nat → Cell Word}
    (executed : Trace M limits program s t) (frame : program.all (avoids region) = Bool.true)
    (known : MemoryAs s region n words) : MemoryAs t region n words :=
  fun i hi => (preserved M region i program frame s t executed.ran).trans (known i hi)

private theorem materialize {s : State Word} {original actual : RegionName} {n : Nat}
    {words : Nat → Cell Word} (key : names.regions original = actual)
    (known : MemoryAs (relabel names.symm s) original n words) : MemoryAs s actual n words :=
  relabel_inverse names s ▸ target_memory (names := names) key known

private theorem retain {M : Algebra Word} {program : List ComputeStmt} {s t : State Word}
    {original actual : RegionName} {n : Nat} {words : Nat → Cell Word}
    (key : names.regions original = actual) (executed : Trace M limits program s t)
    (frame : program.all (avoids actual) = Bool.true)
    (known : MemoryAs (relabel names.symm s) original n words) :
    MemoryAs (relabel names.symm t) original n words :=
  source_memory (names := names) key (keep executed frame (materialize key known))

private theorem layout : slice donorBody 341 36 ++ slice donorBody 377 21 = slice donorBody 341 57 := rfl

structure Scores (s : State Word) : Prop where
  score : local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateScoreExecution.Ready (relabel names.symm s)
  firstQuery : MemoryAs s "candidate_vto_copy_23" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))

structure Ready (s : State Word) : Prop where
  earlier : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell
  later : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell
  earlierWeights : Weights s "candidate_vto_copy_26"
  laterWeights : Weights s "candidate_vto_copy_30"
  values : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16)
  upstream : MemoryAs s "candidate_vmm_4" 524288 (fun _ => bf plus16)
  firstQuery : MemoryAs s "candidate_vto_copy_23" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  secondQuery : MemoryAs s "candidate_vto_copy_27" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  secondKey : MemoryAs s "candidate_vto_copy_28" 262144
    (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (a : State Word) (saved : Scores a)
    (gradient : MemoryAs a "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits ((body.drop 320).take 96) a t ∧ Ready t := by
  let cfg := projectionRest (witnessRest (literalRest rest))
  have score := saved.score
  obtain ⟨oldFirst, executedFirst, firstWords⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateNormalization.first.execute
      rest (relabel names.symm a) score.scores score.sink
  let b := relabel names oldFirst
  have firstRun := CandidateFrontSource.FirstSoftmax.transport (model rest) a oldFirst executedFirst
  have firstProb : MemoryAs b "candidate_vsoftmax" 132096 probabilityCell :=
    target_memory (names := names) (source := "candidate_vsoftmax") (target := "candidate_vsoftmax")
      (by decide +kernel) firstWords
  obtain ⟨c, castFirst, firstCast⟩ := CandidateProbabilityCasts.first rest b firstProb
  have beforeSecond := firstRun.concat castFirst
  have savedQuery := retain (original := "candidate_vcat_2") (actual := "candidate_vcat_2")
    (by decide +kernel) beforeSecond (by decide +kernel) score.query
  have savedKeys := retain (original := "candidate_vcat_3") (actual := "candidate_vcat_3")
    (by decide +kernel) beforeSecond (by decide +kernel) score.keys
  have savedSink := retain (original := "candidate_vto_copy_18") (actual := "candidate_vto_copy_14")
    (by decide +kernel) beforeSecond (by decide +kernel) score.sink
  obtain ⟨p, secondScores, scores, secondQuery, secondKey⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.SecondScoreInputs.execute
      rest (relabel names.symm c) savedQuery savedKeys
  have sinkAtP : MemoryAs p "candidate_vto_copy_18" 8
      (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16) := fun i hi =>
    (preserved (model rest) "candidate_vto_copy_18" i _ (by decide +kernel)
      _ p secondScores.ran).trans (savedSink i hi)
  obtain ⟨oldSecond, executedSecond, secondWords⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateNormalization.second.execute rest p scores sinkAtP
  have queryAfter : MemoryAs oldSecond "candidate_vto_copy_27" 262144
      (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) := fun i hi =>
    (preserved (model rest) "candidate_vto_copy_27" i _ (by decide +kernel)
      p oldSecond executedSecond.ran).trans (secondQuery i hi)
  have keyAfter : MemoryAs oldSecond "candidate_vto_copy_28" 262144
      (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) := fun i hi =>
    (preserved (model rest) "candidate_vto_copy_28" i _ (by decide +kernel)
      p oldSecond executedSecond.ran).trans (secondKey i hi)
  let d := relabel names oldSecond
  have secondRun := CandidateFrontSource.SecondSoftmax.transport (model rest) c oldSecond
    (pin (secondScores.concat executedSecond) layout)
  have secondProb : MemoryAs d "candidate_vsoftmax_1" 132096 probabilityCell :=
    target_memory (names := names) (source := "candidate_vsoftmax_1") (target := "candidate_vsoftmax_1")
      (by decide +kernel) secondWords
  obtain ⟨e, castSecond, secondCast⟩ := CandidateProbabilityCasts.second rest d secondProb
  have shifted := firstRun.concat (castFirst.concat (secondRun.concat castSecond))
  have coeff := retain (original := "candidate_vto_copy_6") (actual := "candidate_vto_copy_6")
    (by decide +kernel) shifted (by decide +kernel) score.outputWeights
  have beforeGradient := source_memory (names := names) (source := "input1") (target := "input1")
    (by decide +kernel) (keep shifted (by decide +kernel) gradient)
  obtain ⟨oldResult, projection, projected⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjection.execute
      cfg (relabel names.symm e) beforeGradient coeff
  let t := relabel names oldResult
  have output := CandidateFrontSource.UpstreamProjection.transport (model rest) e oldResult projection
  refine ⟨t, pin (shifted.concat output) (by rfl), ?_⟩
  have afterFirst := castFirst.concat (secondRun.concat (castSecond.concat output))
  have afterFirstCast := secondRun.concat (castSecond.concat output)
  have afterSecond := castSecond.concat output
  exact ⟨keep afterFirst (by decide +kernel) firstProb,
    keep afterSecond (by decide +kernel) secondProb,
    keep afterFirstCast (by decide +kernel) firstCast,
    keep output (by decide +kernel) secondCast,
    keep (shifted.concat output) (by decide +kernel) (materialize
      (original := "candidate_vbmm_1") (actual := "candidate_vbmm_1") (by decide +kernel) score.values),
    target_memory (names := names) (source := "candidate_vmm_4") (target := "candidate_vmm_4")
      (by decide +kernel) projected,
    keep (shifted.concat output) (by decide +kernel) saved.firstQuery,
    keep afterSecond (by decide +kernel) (target_memory (names := names)
      (source := "candidate_vto_copy_27") (target := "candidate_vto_copy_27") (by decide +kernel) queryAfter),
    keep afterSecond (by decide +kernel) (target_memory (names := names)
      (source := "candidate_vto_copy_28") (target := "candidate_vto_copy_28") (by decide +kernel) keyAfter)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.AttentionContinuation

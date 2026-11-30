import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutedPrefix
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal33
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate33

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.RoutedCounts

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CounterexampleInputs (bounds model sample)
open CounterexampleWords (count)
open RoutedScores (preserve)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

structure ScoreStore (rest : Algebra Word) where
  code : List ComputeStmt
  buffer : RegionName
  execute : ∀ s, ∃ t, Trace (model rest) bounds code s t ∧ Frames [(buffer, 512)] s t

def originalStore (rest : Algebra Word) : ScoreStore rest where
  code := (Backward.Original33.source 512).surfaceBody
  buffer := "vmul_8"
  execute := by
    intro s
    let t := Backward.Original33.evaluate rest 512 s
    refine ⟨t.val, ⟨t.property, Backward.Original33.safe rest 512 s bounds
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩, ?_⟩
    intro q off outside
    exact Backward.Original33.frame rest 512 s q off (outside ("vmul_8", 512) (by simp))

def candidateStore (rest : Algebra Word) : ScoreStore rest where
  code := (Backward.Candidate33.source 512).surfaceBody
  buffer := "candidate_vmul_8"
  execute := by
    intro s
    let t := Backward.Candidate33.evaluate rest 512 s
    refine ⟨t.val, ⟨t.property, Backward.Candidate33.safe rest 512 s bounds
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩, ?_⟩
    intro q off outside
    exact Backward.Candidate33.frame rest 512 s q off (outside ("candidate_vmul_8", 512) (by simp))

structure Plan (rest : Algebra Word) where
  routing : RoutedPrefix.Regions
  scores : ScoreStore rest
  secondCount : ExpertCount.Names

def code {rest : Algebra Word} (d : Plan rest) : List ComputeStmt :=
  RoutedPrefix.code d.routing ++ d.scores.code ++ ExpertCount.code d.secondCount

def writes {rest : Algebra Word} (d : Plan rest) : List Window :=
  RoutedPrefix.writes d.routing ++ [(d.scores.buffer, 512), (d.secondCount.destination, 16)]

structure Fits {rest : Algebra Word} (d : Plan rest) : Prop where
  routing : RoutedPrefix.Fits d.routing
  linked : d.secondCount.source = d.routing.second.route.mask
  countIn : 512 ≤ bounds d.secondCount.source
  countOut : 16 ≤ bounds d.secondCount.destination
  maskPreserved : d.secondCount.source ∉ ([(d.scores.buffer, 512)] : List Window).map Prod.fst
  firstCountPreserved : d.routing.firstCount.destination ∉
    ([(d.scores.buffer, 512), (d.secondCount.destination, 16)] : List Window).map Prod.fst
  sigmoidPreserved : d.routing.second.scores.sigmoid ∉
    ([(d.scores.buffer, 512), (d.secondCount.destination, 16)] : List Window).map Prod.fst
  denomPreserved : d.routing.second.scores.denominator ∉
    ([(d.scores.buffer, 512), (d.secondCount.destination, 16)] : List Window).map Prod.fst
  enabledPreserved : d.routing.second.route.enabled ∉
    ([(d.scores.buffer, 512), (d.secondCount.destination, 16)] : List Window).map Prod.fst

structure Observations {rest : Algebra Word} (d : Plan rest) (s : State Word) : Prop where
  first : ∀ e : Fin 16, s.mem d.routing.firstCount.destination e.val = Cell.mk .int (count Bool.false e.val)
  second : ∀ e : Fin 16, s.mem d.secondCount.destination e.val = Cell.mk .int (count Bool.true e.val)
  sigmoid : ∀ i < 512, s.mem d.routing.second.scores.sigmoid i =
    Cell.mk .real (store32 (NumericStages.witnessSigmoid i))
  denominator : ∀ row < 32, s.mem d.routing.second.scores.denominator row =
    Cell.mk .real (store32 (PrepareScores.denominatorAt row))
  enabled : ∀ i : Fin 32, s.mem d.routing.second.route.enabled i.val =
    Cell.mk .bool (CounterexampleWords.active Bool.true i.val)

theorem execute (rest : Algebra Word) (d : Plan rest) (fit : Fits d) :
    ∃ t, Trace (model rest) bounds (code d) sample t ∧ Frames (writes d) sample t ∧ Observations d t := by
  obtain ⟨routed, routeRun, routeFrame, firstCount, selected⟩ :=
    RoutedPrefix.execute rest d.routing fit.routing
  obtain ⟨weighted, weightRun, weightFrame⟩ := d.scores.execute routed
  obtain ⟨t, countRun, countFrame, secondCount⟩ :=
    Routing.count_experts rest d.secondCount Bool.true bounds weighted fit.countIn fit.countOut (fun i => by
      rw [preserve weightFrame _ _ fit.maskPreserved, fit.linked]
      exact selected.mask i)
  have kept := weightFrame.append countFrame
  exact ⟨t, routeRun.concat (weightRun.concat countRun), routeFrame.append kept,
    ⟨(fun e => (preserve kept _ _ fit.firstCountPreserved).trans (firstCount e)),
     secondCount,
     (fun i h => (preserve kept _ _ fit.sigmoidPreserved).trans (selected.sigmoid i h)),
     (fun row h => (preserve kept _ _ fit.denomPreserved).trans (selected.denominator row h)),
     (fun i => (preserve kept _ _ fit.enabledPreserved).trans (selected.enabled i))⟩⟩

def original (rest : Algebra Word) : Plan rest :=
  ⟨RoutedPrefix.original, originalStore rest, ExpertCount.originalSecond⟩

def candidate (rest : Algebra Word) : Plan rest :=
  ⟨RoutedPrefix.candidate, candidateStore rest, ExpertCount.candidateSecond⟩

private theorem original_split :
    (StageSources.originalStages.take 35).flatten =
      (StageSources.originalStages.take 33).flatten ++ StageSources.originalStages[33]! ++
        StageSources.originalStages[34]! := rfl

theorem original_source (rest : Algebra Word) :
    (StageSources.originalStages.take 35).flatten = code (original rest) := by
  change (StageSources.originalStages.take 35).flatten = RoutedPrefix.code RoutedPrefix.original ++
    (Backward.Original33.source 512).surfaceBody ++ ExpertCount.code ExpertCount.originalSecond
  rw [original_split, RoutedPrefix.original_source, Backward.Original33.source_exact,
    ExpertCount.originalSecond_source]

theorem original_fits (rest : Algebra Word) : Fits (original rest) := by
  refine ⟨RoutedPrefix.original_fits, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 512 ≤ bounds "vbitwise_and_1"
    decide +kernel
  · change 16 ≤ bounds "vsum_8"
    decide +kernel
  · change ("vbitwise_and_1" : RegionName) ∉ (["vmul_8"] : List RegionName)
    decide
  · change ("vsum_2" : RegionName) ∉ (["vmul_8", "vsum_8"] : List RegionName)
    decide
  · change ("vsigmoid_1" : RegionName) ∉ (["vmul_8", "vsum_8"] : List RegionName)
    decide
  · change ("vadd_1" : RegionName) ∉ (["vmul_8", "vsum_8"] : List RegionName)
    decide
  · change ("vbitwise_not_1" : RegionName) ∉ (["vmul_8", "vsum_8"] : List RegionName)
    decide

private theorem candidate_split :
    (StageSources.candidateStages.take 35).flatten =
      (StageSources.candidateStages.take 33).flatten ++ StageSources.candidateStages[33]! ++
        StageSources.candidateStages[34]! := rfl

theorem candidate_source (rest : Algebra Word) :
    (StageSources.candidateStages.take 35).flatten = code (candidate rest) := by
  change (StageSources.candidateStages.take 35).flatten = RoutedPrefix.code RoutedPrefix.candidate ++
    (Backward.Candidate33.source 512).surfaceBody ++ ExpertCount.code ExpertCount.candidateSecond
  rw [candidate_split, RoutedPrefix.candidate_source, Backward.Candidate33.source_exact,
    ExpertCount.candidateSecond_source]

theorem candidate_fits (rest : Algebra Word) : Fits (candidate rest) := by
  refine ⟨RoutedPrefix.candidate_fits, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 512 ≤ bounds "candidate_vmul_7"
    decide +kernel
  · change 16 ≤ bounds "candidate_vsum_8"
    decide +kernel
  · change ("candidate_vmul_7" : RegionName) ∉ (["candidate_vmul_8"] : List RegionName)
    decide
  · change ("candidate_vsum_2" : RegionName) ∉ (["candidate_vmul_8", "candidate_vsum_8"] : List RegionName)
    decide
  · change ("candidate_vsigmoid_1" : RegionName) ∉ (["candidate_vmul_8", "candidate_vsum_8"] : List RegionName)
    decide
  · change ("candidate_vadd_1" : RegionName) ∉ (["candidate_vmul_8", "candidate_vsum_8"] : List RegionName)
    decide
  · change ("candidate_vbitwise_not_1" : RegionName) ∉ (["candidate_vmul_8", "candidate_vsum_8"] : List RegionName)
    decide

#axiomsClean execute
#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean original_fits
#axiomsClean candidate_fits

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.RoutedCounts

import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.Warmup
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutedScores

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.RoutedPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window)
open CounterexampleInputs (bounds model sample)
open CounterexampleWords (active count)
open RoutedScores (preserve)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

structure Regions where
  warmup : Warmup.Regions
  first : RoutedScores.Stages
  firstCount : ExpertCount.Names
  second : RoutedScores.Stages

def code (d : Regions) : List ComputeStmt :=
  Warmup.code d.warmup ++ RoutedScores.code d.first ++ ExpertCount.code d.firstCount ++
    RoutedScores.code d.second

def writes (d : Regions) : List Window :=
  Warmup.writes d.warmup ++ RoutedScores.writes d.first ++ [(d.firstCount.destination, 16)] ++
    RoutedScores.writes d.second

structure Fits (d : Regions) : Prop where
  warmup : Warmup.Fits d.warmup
  first : RoutedScores.Fits d.first
  second : RoutedScores.Fits d.second
  inputStaysAfterWarmup : ("input0" : RegionName) ∉ (Warmup.writes d.warmup).map Prod.fst
  inputStaysAfterFirst : ("input0" : RegionName) ∉ (RoutedScores.writes d.first).map Prod.fst
  countKeepsInput : ("input0" : RegionName) ∉ [(d.firstCount.destination, 16)].map Prod.fst
  countKeepsSecondGate : d.second.route.gate ∉ [(d.firstCount.destination, 16)].map Prod.fst
  firstKeepsSecondGate : d.second.route.gate ∉ (RoutedScores.writes d.first).map Prod.fst
  secondKeepsFirstCount : d.firstCount.destination ∉ (RoutedScores.writes d.second).map Prod.fst
  firstGate : d.first.route.gate = d.warmup.gateFirst
  secondGate : d.second.route.gate = d.warmup.gateSecond
  countFrom : d.firstCount.source = d.first.route.mask
  countInput : 512 ≤ bounds d.firstCount.source
  countOutput : 16 ≤ bounds d.firstCount.destination

theorem execute (rest : Algebra Word) (d : Regions) (fit : Fits d) :
    ∃ t, Trace (model rest) bounds (code d) sample t ∧ Frames (writes d) sample t ∧
      (∀ e : Fin 16, t.mem d.firstCount.destination e.val = Cell.mk .int (count Bool.false e.val)) ∧
      RoutedScores.Observations d.second Bool.true t := by
  obtain ⟨started, warm, warmFrame, firstGate, secondGate⟩ := Warmup.warmup rest d.warmup fit.warmup
  have startedInput (i : Nat) (_ : i < 512) :
      started.mem "input0" i = Cell.mk .bf16 (store16 (NumericStages.logitsWord i)) := by
    rw [preserve warmFrame "input0" i fit.inputStaysAfterWarmup]
    rfl
  obtain ⟨first, firstRun, firstFrame, firstCells⟩ :=
    RoutedScores.execute rest d.first Bool.false fit.first started startedInput (fun i => by
      rw [fit.firstGate]
      exact firstGate i)
  obtain ⟨counted, countRun, countFrame, countedCells⟩ :=
    Routing.count_experts rest d.firstCount Bool.false bounds first fit.countInput fit.countOutput
      (fun i => by rw [fit.countFrom]; exact firstCells.mask i)
  have countedInput (i : Nat) (inside : i < 512) :
      counted.mem "input0" i = Cell.mk .bf16 (store16 (NumericStages.logitsWord i)) :=
    (preserve countFrame "input0" i fit.countKeepsInput).trans
      ((preserve firstFrame "input0" i fit.inputStaysAfterFirst).trans (startedInput i inside))
  have countedGate (i : Fin 32) :
      counted.mem d.second.route.gate i.val = Cell.mk .bool (!(active Bool.true i.val)) := by
    rw [preserve countFrame _ _ fit.countKeepsSecondGate, preserve firstFrame _ _ fit.firstKeepsSecondGate,
      fit.secondGate]
    exact secondGate i
  obtain ⟨t, secondRun, secondFrame, secondCells⟩ :=
    RoutedScores.execute rest d.second Bool.true fit.second counted countedInput countedGate
  exact ⟨t, warm.concat (firstRun.concat (countRun.concat secondRun)),
    warmFrame.append (firstFrame.append (countFrame.append secondFrame)), (fun e =>
      (preserve secondFrame _ _ fit.secondKeepsFirstCount).trans (countedCells e)), secondCells⟩

def original : Regions := ⟨Warmup.original, RoutedScores.originalFirst, ExpertCount.originalFirst,
  RoutedScores.originalSecond⟩

def candidate : Regions := ⟨Warmup.candidate, RoutedScores.candidateFirst, ExpertCount.candidateFirst,
  RoutedScores.candidateSecond⟩

theorem original_source : (StageSources.originalStages.take 33).flatten = code original := rfl

theorem candidate_source : (StageSources.candidateStages.take 33).flatten = code candidate := rfl

theorem original_fits : Fits original := by
  constructor
  · exact Warmup.original_fits
  · exact RoutedScores.originalFirst_fits
  · exact RoutedScores.originalSecond_fits
  all_goals decide +kernel

theorem candidate_fits : Fits candidate := by
  constructor
  · exact Warmup.candidate_fits
  · exact RoutedScores.candidateFirst_fits
  · exact RoutedScores.candidateSecond_fits
  all_goals decide +kernel

#axiomsClean execute
#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean original_fits
#axiomsClean candidate_fits

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.RoutedPrefix

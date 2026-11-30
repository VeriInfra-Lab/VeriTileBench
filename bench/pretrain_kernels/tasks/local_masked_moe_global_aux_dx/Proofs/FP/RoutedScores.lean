import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RouteSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.ScoreSources

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.RoutedScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window Outside)
open CounterexampleInputs (bounds model)
open CounterexampleWords (active selected)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

structure Stages where
  regs : PrepareScores.Registers
  scores : PrepareScores.Regions
  route : Routing.Group

def code (d : Stages) : List ComputeStmt :=
  PrepareScores.code d.regs d.scores ++ Routing.groupCode d.route

def writes (d : Stages) : List Window :=
  PrepareScores.writes d.scores ++ Routing.groupWrites d.route

theorem preserve {s t : State Word} {written : List Window} (keep : Frames written s t)
    (region : RegionName) (off : Nat) (elsewhere : region ∉ written.map Prod.fst) :
    t.mem region off = s.mem region off := by
  apply keep
  intro w stores
  left
  intro same
  apply elsewhere
  rw [same]
  exact List.mem_map.mpr ⟨w, stores, rfl⟩

structure Fits (d : Stages) : Prop where
  scores : PrepareScores.Fits d.scores bounds
  route : Routing.GroupBounds d.route bounds
  links : Routing.GroupLinks d.route
  clean : d.route.regions.clean = d.scores.clean
  gate : d.route.gate ∉ (PrepareScores.writes d.scores).map Prod.fst
  sigmoid : d.scores.sigmoid ∉ (Routing.groupWrites d.route).map Prod.fst
  denominator : d.scores.denominator ∉ (Routing.groupWrites d.route).map Prod.fst
  normalized : d.scores.normalized ∉ (Routing.groupWrites d.route).map Prod.fst

structure Observations (d : Stages) (group : Bool) (s : State Word) : Prop where
  mask : ∀ i : Fin 512, s.mem d.route.mask i.val =
    Cell.mk .bool (active group (i.val / 16) && selected (i.val / 16) (i.val % 16))
  enabled : ∀ i : Fin 32, s.mem d.route.enabled i.val = Cell.mk .bool (active group i.val)
  sigmoid : ∀ i < 512, s.mem d.scores.sigmoid i = Cell.mk .real (store32 (NumericStages.witnessSigmoid i))
  denominator : ∀ row < 32, s.mem d.scores.denominator row =
    Cell.mk .real (store32 (PrepareScores.denominatorAt row))
  normalized : ∀ i : Fin 512, s.mem d.scores.normalized i.val = Cell.mk .real (SortWitness.scores i)

theorem execute (rest : Algebra Word) (d : Stages) (group : Bool) (fit : Fits d) (s : State Word)
    (raw : ∀ i < 512, s.mem "input0" i = Cell.mk .bf16 (store16 (NumericStages.logitsWord i)))
    (gate : ∀ i : Fin 32, s.mem d.route.gate i.val = Cell.mk .bool (!(active group i.val))) :
    ∃ t, Trace (model rest) bounds (code d) s t ∧ Frames (writes d) s t ∧ Observations d group t := by
  obtain ⟨prepared, scores, scoresFrame, clean, normalized, sigmoid, denominator⟩ :=
    PrepareScores.prepare_scores rest d.regs d.scores bounds fit.scores s raw
  have readClean (i : Fin 512) :
      (prepared.mem d.route.regions.clean i.val).read .real = SortWitness.scores i := by
    rw [fit.clean, clean, Cell.read_same]
  have readGate (i : Fin 32) :
      prepared.mem d.route.gate i.val = Cell.mk .bool (!(active group i.val)) :=
    (preserve scoresFrame d.route.gate i.val fit.gate).trans (gate i)
  obtain ⟨t, routing, routingFrame, mask, enabled⟩ :=
    Routing.select_group rest d.route group bounds fit.route fit.links prepared readClean readGate
  refine ⟨t, scores.concat routing, scoresFrame.append routingFrame, ⟨mask, enabled, ?_, ?_, ?_⟩⟩
  · intro i inside
    exact (preserve routingFrame d.scores.sigmoid i fit.sigmoid).trans (sigmoid i inside)
  · intro row inside
    exact (preserve routingFrame d.scores.denominator row fit.denominator).trans (denominator row inside)
  · intro i
    exact (preserve routingFrame d.scores.normalized i.val fit.normalized).trans (normalized i)

def originalFirst : Stages :=
  ⟨PrepareScores.firstStems, PrepareScores.originalFirst, Routing.originalFirstGroup⟩

theorem originalFirst_source :
    ((StageSources.originalStages.drop 4).take 14).flatten = code originalFirst := rfl

theorem originalFirst_fits : Fits originalFirst := by
  constructor
  · exact PrepareScores.originalFirst_fits
  · exact Routing.originalFirst_fits
  · exact Routing.originalFirst_linked
  all_goals decide +kernel

def originalSecond : Stages :=
  ⟨PrepareScores.secondStems, PrepareScores.originalSecond, Routing.originalSecondGroup⟩

theorem originalSecond_source :
    ((StageSources.originalStages.drop 19).take 14).flatten = code originalSecond := rfl

theorem originalSecond_fits : Fits originalSecond := by
  constructor
  · exact PrepareScores.originalSecond_fits
  · exact Routing.originalSecond_fits
  · exact Routing.originalSecond_linked
  all_goals decide +kernel

def candidateFirst : Stages :=
  ⟨PrepareScores.firstStems, PrepareScores.candidateFirst, Routing.candidateFirstGroup⟩

theorem candidateFirst_source :
    ((StageSources.candidateStages.drop 4).take 14).flatten = code candidateFirst := rfl

theorem candidateFirst_fits : Fits candidateFirst := by
  constructor
  · exact PrepareScores.candidateFirst_fits
  · exact Routing.candidateFirst_fits
  · exact Routing.candidateFirst_linked
  all_goals decide +kernel

def candidateSecond : Stages :=
  ⟨PrepareScores.secondStems, PrepareScores.candidateSecond, Routing.candidateSecondGroup⟩

theorem candidateSecond_source :
    ((StageSources.candidateStages.drop 19).take 14).flatten = code candidateSecond := rfl

theorem candidateSecond_fits : Fits candidateSecond := by
  constructor
  · exact PrepareScores.candidateSecond_fits
  · exact Routing.candidateSecond_fits
  · exact Routing.candidateSecond_linked
  all_goals decide +kernel

#axiomsClean preserve
#axiomsClean execute
#axiomsClean originalFirst_source
#axiomsClean originalFirst_fits
#axiomsClean originalSecond_source
#axiomsClean originalSecond_fits
#axiomsClean candidateFirst_source
#axiomsClean candidateFirst_fits
#axiomsClean candidateSecond_source
#axiomsClean candidateSecond_fits

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.RoutedScores

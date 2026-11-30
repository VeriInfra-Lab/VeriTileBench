import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.NaNLiteral
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutingMask

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Warmup

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Window Outside)
open CounterexampleInputs (bounds cells lengthOf model sample)
open CounterexampleWords (active)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure Regions where
  nanFirst : RegionName
  nanSecond : RegionName
  gateFirst : RegionName
  gateSecond : RegionName

def lengthFirst : RegionName := "constantf1ebabb642"
def lengthSecond : RegionName := "constant0d12534efc"

def code (d : Regions) : List ComputeStmt :=
  NumericStages.nanSource "r0" 1 d.nanFirst ++
  NumericStages.nanSource "r1" 1 d.nanSecond ++
  DenseBool.code 32 "r2" (Routing.gateExpr "r2" lengthFirst) d.gateFirst ++
  DenseBool.code 32 "r3" (Routing.gateExpr "r3" lengthSecond) d.gateSecond

def writes (d : Regions) : List Window :=
  [(d.nanFirst, 1), (d.nanSecond, 1), (d.gateFirst, 32), (d.gateSecond, 32)]

structure Fits (d : Regions) : Prop where
  nanFirst : 1 ≤ bounds d.nanFirst
  nanSecond : 1 ≤ bounds d.nanSecond
  lengthFitFirst : 4 ≤ bounds lengthFirst
  lengthFitSecond : 4 ≤ bounds lengthSecond
  gateFirst : 32 ≤ bounds d.gateFirst
  gateSecond : 32 ≤ bounds d.gateSecond
  firstLenNanFirst : lengthFirst ≠ d.nanFirst
  firstLenNanSecond : lengthFirst ≠ d.nanSecond
  secondLenNanFirst : lengthSecond ≠ d.nanFirst
  secondLenNanSecond : lengthSecond ≠ d.nanSecond
  secondLenGateFirst : lengthSecond ≠ d.gateFirst
  gatesDistinct : d.gateFirst ≠ d.gateSecond

private theorem untouched {region written : RegionName} {size off : Nat}
    (different : region ≠ written) : Outside [(written, size)] region off := by
  intro window includes
  simp only [List.mem_singleton] at includes
  subst window
  exact Or.inl different

theorem warmup (rest : Algebra Word) (d : Regions) (fit : Fits d) :
    ∃ t, Trace (model rest) bounds (code d) sample t ∧ Frames (writes d) sample t ∧
      (∀ i : Fin 32, t.mem d.gateFirst i.val = Cell.mk .bool (!(active Bool.false i.val))) ∧
      (∀ i : Fin 32, t.mem d.gateSecond i.val = Cell.mk .bool (!(active Bool.true i.val))) := by
  let first := NumericStages.nanRun "r0" rest 1 d.nanFirst sample
  let second := NumericStages.nanRun "r1" rest 1 d.nanSecond first.val
  have firstTrace : Trace (model rest) bounds (NumericStages.nanSource "r0" 1 d.nanFirst) sample first.val :=
    ⟨first.property, NumericStages.nan_safe "r0" rest 1 d.nanFirst bounds fit.nanFirst sample⟩
  have secondTrace : Trace (model rest) bounds (NumericStages.nanSource "r1" 1 d.nanSecond) first.val second.val :=
    ⟨second.property, NumericStages.nan_safe "r1" rest 1 d.nanSecond bounds fit.nanSecond first.val⟩
  have firstFrame : Frames [(d.nanFirst, 1)] sample first.val := by
    intro region off outside
    exact NumericStages.nan_frame "r0" rest 1 d.nanFirst sample region off
      (outside (d.nanFirst, 1) (by simp))
  have secondFrame : Frames [(d.nanSecond, 1)] first.val second.val := by
    intro region off outside
    exact NumericStages.nan_frame "r1" rest 1 d.nanSecond first.val region off
      (outside (d.nanSecond, 1) (by simp))
  have firstLengths (i : Nat) (_ : i < 4) :
      second.val.mem lengthFirst i = Cell.mk .int (lengthOf Bool.false i) := by
    rw [secondFrame _ _ (untouched fit.firstLenNanSecond)]
    rw [firstFrame _ _ (untouched fit.firstLenNanFirst)]
    rfl
  obtain ⟨a, firstGate, firstGateFrame, firstCells⟩ :=
    Routing.inactive_rows "r2" Bool.false lengthFirst d.gateFirst (model rest) bounds second.val
      fit.lengthFitFirst fit.gateFirst firstLengths
  have secondLengths (i : Nat) (_ : i < 4) : a.mem lengthSecond i = Cell.mk .int (lengthOf Bool.true i) := by
    rw [firstGateFrame _ _ (untouched fit.secondLenGateFirst)]
    rw [secondFrame _ _ (untouched fit.secondLenNanSecond)]
    rw [firstFrame _ _ (untouched fit.secondLenNanFirst)]
    rfl
  obtain ⟨t, secondGate, secondGateFrame, secondCells⟩ :=
    Routing.inactive_rows "r3" Bool.true lengthSecond d.gateSecond (model rest) bounds a
      fit.lengthFitSecond fit.gateSecond secondLengths
  refine ⟨t, firstTrace.concat (secondTrace.concat (firstGate.concat secondGate)),
    firstFrame.append (secondFrame.append (firstGateFrame.append secondGateFrame)), ?_, secondCells⟩
  intro i
  rw [secondGateFrame _ _ (untouched fit.gatesDistinct)]
  exact firstCells i

def original : Regions := ⟨"literal_nan0", "literal_nan1", "vge", "vge_1"⟩
def candidate : Regions := ⟨"candidate_literal_nan0", "candidate_literal_nan1", "candidate_vge", "candidate_vge_1"⟩

theorem original_source : (StageSources.originalStages.take 4).flatten = code original := rfl

theorem candidate_source : (StageSources.candidateStages.take 4).flatten = code candidate := rfl

theorem original_fits : Fits original := by constructor <;> decide +kernel

theorem candidate_fits : Fits candidate := by constructor <;> decide +kernel

#axiomsClean warmup
#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean original_fits
#axiomsClean candidate_fits

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Warmup

import bench.bug_detection.tasks.moe_router_bf16.Proofs.FP.Failure
import bench.bug_detection.tasks.moe_router_bf16.Contract

namespace VeriTile.Bench.BugDetection.moe_router_bf16.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open FP.Structural
open scoped VeriTile.Spec

abbrev Rules := Spec.Assumptions FP.GuardedFragment

/-- Primitive numerical models are explicit. No whole-program callback runs. -/
def original {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

def candidate {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.candidate, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

/-- Equivalence of the checked-in kernels under the supplied primitive models and rule domain. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

def inequivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  ¬ equivalenceProblem M N Allowed D R

/-- An exact output/interface mismatch is separate from refuting ≡[R]. -/
def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial ∧
    runSchedule [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial = some left ∧
    runSchedule [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial = some right ∧
    ∃ offset < 16*2048, left.mem "out" offset ≠ right.mem "out" offset


open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.MoERouterBF16 (reference_source candidate_returns_none)
open VeriTile.Triton.FP.MoETopKRenorm (profile vals bounds bounded witnessState witness_typed executions)
set_option maxRecDepth 18500
set_option maxHeartbeats 6000000

theorem typed_io_matches :
    IO.FP.io Carrier=VeriTile.Triton.FP.MoETopKRenorm.interface Carrier := rfl

theorem candidate_no_result (M : Algebra Carrier) (state : State Carrier) (D : FP.Guarded.Domain Carrier) :
    runSchedule (candidate M (fun _=>True) D).jobs state=none := by
  simp only [candidate,runSchedule_singleton]
  exact candidate_returns_none M _

/-- The same typed sparse input gives a safe complete reference run. The
candidate overwrites its BF16 routing register with an FP32 tile. The next
iteration still reads the BF16 register, so the checked-in launch returns no state. -/
theorem fp_counterexample (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) :
    (IO.FP.io Carrier).InBounds bounds vals ∧ (IO.FP.io Carrier).InputCells vals witnessState ∧
    IO.FP.admissible vals ∧
    ScheduleSafe bounds (original (profile rest) (fun _=>True) D).jobs witnessState ∧
    (∃ left, runSchedule (original (profile rest) (fun _=>True) D).jobs witnessState=some left) ∧
    runSchedule (candidate (profile rest) (fun _=>True) D).jobs witnessState=none := by
  obtain ⟨safe,_,left,_,successful,_,_,_⟩ := executions rest
  have leftSafe : ScheduleSafe bounds (original (profile rest) (fun _=>True) D).jobs witnessState := by
    rw [original,reference_source]
    exact safe
  have reference_run : runSchedule (original (profile rest) (fun _=>True) D).jobs witnessState=some left := by
    rw [original,reference_source]
    exact successful
  exact ⟨bounded,witness_typed,trivial,leftSafe,⟨left,reference_run⟩,candidate_no_result _ _ D⟩

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (profile rest) (profile rest) (fun _=>True) D R := by
  intro equalPrograms
  obtain ⟨valid,typed,admissible,_,⟨left,successful⟩,failed⟩ := fp_counterexample rest D
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (original (profile rest) (fun _=>True) D) (candidate (profile rest) (fun _=>True) D)
    R equalPrograms vals ⟨admissible,trivial⟩ bounds valid witnessState typed
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    successful,failed,Option.map_some,Option.map_none,reduceCtorEq] at observation

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence
end
end VeriTile.Bench.BugDetection.moe_router_bf16.FixedModel

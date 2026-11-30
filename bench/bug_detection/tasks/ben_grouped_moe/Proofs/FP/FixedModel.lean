import bench.bug_detection.tasks.ben_grouped_moe.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_grouped_moe.Contract

namespace VeriTile.Bench.BugDetection.ben_grouped_moe.FixedModel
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

/-- FP equivalence under the displayed input and rule domains and primitive models. -/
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
open VeriTile.Triton.FP.MoETopKRenorm (profile)
set_option maxRecDepth 16500
set_option maxHeartbeats 7000000

/-- On the same finite typed input, the reference completes safely.
The candidate's pack loop overwrites its BF16 weight register with an FP32
assignment. On the next slot it still reads the BF16 register, so its
checked-in launch returns no state. -/
theorem fp_counterexample (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) :
    (IO.FP.io Carrier).InBounds FPWitness.bounds FPWitness.vals ∧
    (IO.FP.io Carrier).InputCells FPWitness.vals FPWitness.sample ∧
    IO.FP.admissible FPWitness.vals ∧
    ScheduleSafe FPWitness.bounds (original (profile rest) (fun _=>True) D).jobs FPWitness.sample ∧
    (∃ left, runSchedule (original (profile rest) (fun _=>True) D).jobs FPWitness.sample=some left) ∧
    runSchedule (candidate (profile rest) (fun _=>True) D).jobs FPWitness.sample=none := by
  obtain ⟨safe,successful⟩ := FPWitness.original_runs rest
  exact ⟨FPWitness.bounded,FPWitness.typed,trivial,safe,successful,FPWitness.candidate_fails _ _⟩

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (profile rest) (profile rest) (fun _=>True) D R := by
  intro equalPrograms
  obtain ⟨valid,typed,admissible,_,⟨left,successful⟩,failed⟩ := fp_counterexample rest D
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (original (profile rest) (fun _=>True) D) (candidate (profile rest) (fun _=>True) D)
    R equalPrograms FPWitness.vals ⟨admissible,trivial⟩ FPWitness.bounds valid FPWitness.sample typed
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    successful,failed,Option.map_some,Option.map_none,reduceCtorEq] at observation

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

end
end VeriTile.Bench.BugDetection.ben_grouped_moe.FixedModel

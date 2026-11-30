import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Execution
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Contract

namespace VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_dx.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 50000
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

open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.ChunkedLM (model)
open VeriTile.Triton.FP.ChunkedLM.DX

set_option maxRecDepth 32000
set_option maxHeartbeats 27000000

theorem old_write_declared :
    ∀ p ∈ originalWrites, p ∈ outputPorts.map activeRegion := by
  have declared : originalWrites.all (fun x=>decide (x∈outputPorts.map activeRegion))=Bool.true := by
    decide +kernel
  intro p h
  exact of_decide_eq_true (List.all_eq_true.mp declared p h)

theorem new_write_declared :
    ∀ p ∈ candidateWrites, p ∈ outputPorts.map activeRegion := by
  have declared : candidateWrites.all (fun x=>decide (x∈outputPorts.map activeRegion))=Bool.true := by
    decide +kernel
  intro p h
  exact of_decide_eq_true (List.all_eq_true.mp declared p h)

/-- The original and candidate retain each token's complete ordered dot and
its FP32 row reductions. The candidate writes the four disjoint token ranges
back at their original offsets. Both launches preserve the exterior frame. -/
specification fp_equivalence (rest : Algebra Word) (Allowed : (IO.FP.io Word).Inputs→Prop)
    (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) Allowed D R := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals accepted bounds valid initial typed
  let leftJob : Invocation Word := {kernel := Kernels.original, backend := model rest, pids:=fun _=>0}
  let rightJob : Invocation Word := {kernel := Kernels.candidate, backend := model rest, pids:=fun _=>0}
  let seed := leftJob.initial initial
  have newSeed : rightJob.initial initial=seed := rfl
  have inputLabels := labels_in_range typed accepted.1
  have nonnegative : ∀ i, i<320 → 0 ≤ (seed.mem "parameter1" i).read .int := by
    intro i inside
    change 0 ≤ ((leftJob.initial initial).mem "parameter1" i).read .int
    rw [Invocation.initial_mem]
    exact inputLabels i inside
  obtain ⟨left,right,done⟩ := execute rest bounds (capacities valid) seed nonnegative
  refine ⟨?_,?_,left,right,?_,?_,?_,?_,?_⟩
  · change ScheduleSafe bounds [leftJob] initial
    rw [scheduleSafe_singleton]
    exact done.oldTrace.safe
  · change ScheduleSafe bounds [rightJob] initial
    rw [scheduleSafe_singleton]
    simpa only [newSeed] using done.newTrace.safe
  · change runSchedule [leftJob] initial=some left
    rw [runSchedule_singleton]
    exact done.oldTrace.ran
  · change runSchedule [rightJob] initial=some right
    rw [runSchedule_singleton]
    simpa only [Invocation.run,FP.Structural.exec,newSeed] using done.newTrace.ran
  · intro slot j _
    have unique : slot=(0:Fin 1) := Fin.eq_zero slot
    subst slot
    change TileIndex [20480] at j
    obtain ⟨i,⟨⟩⟩ := j
    change mapCell id (left.mem "out" (TileShape.linearIndex [20480] (i,PUnit.unit))) =
      mapCell id (right.mem "out" (TileShape.linearIndex [20480] (i,PUnit.unit)))
    rw [flat_index]
    exact congrArg (mapCell id) (done.same i.val i.isLt)
  · intro q i exterior
    exact (done.oldFrame q i (fun p hp=>outside_io exterior p (old_write_declared p hp))).trans
      (congrFun (congrFun (Invocation.initial_mem leftJob initial) q) i)
  · intro q i exterior
    exact (done.newFrame q i (fun p hp=>outside_io exterior p (new_write_declared p hp))).trans
      (congrFun (congrFun (Invocation.initial_mem leftJob initial) q) i)

#axiomsClean old_write_declared
#axiomsClean new_write_declared
#axiomsClean fp_equivalence
end
end VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_dx.FixedModel

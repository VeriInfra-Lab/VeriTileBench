import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Contract
import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.IO

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.FixedModel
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

/-- Equivalence of the checked-in kernels under the supplied models and rule domain. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open DensePrefix (model executeAll all_capacities outsideOriginal outsideCandidate)
open VeriTile.Triton.FP.PermutePair (Word)
set_option maxHeartbeats 20000000

/-- The checked-in graphs agree on every output cell under the shared typed
arithmetic model. The repeated candidate normalization reads the same expert counts. -/
specification fp_equivalence (rest : Algebra Word) (Allowed : (IO.FP.io Word).Inputs → Prop)
    (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) Allowed D R := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds valid initial _
  let old : Invocation Word := {kernel := Kernels.original, backend := model rest, pids := fun _ => 0}
  let new : Invocation Word := {kernel := Kernels.candidate, backend := model rest, pids := fun _ => 0}
  let seed := old.initial initial
  have newSeed : new.initial initial = seed := rfl
  obtain ⟨a, b, left, right, output, leftFrame, rightFrame⟩ :=
    executeAll rest bounds (all_capacities valid) seed
  refine ⟨?_, ?_, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · change ScheduleSafe bounds [old] initial
    rw [scheduleSafe_singleton]
    exact left.safe
  · change ScheduleSafe bounds [new] initial
    rw [scheduleSafe_singleton]
    simpa only [newSeed] using right.safe
  · change runSchedule [old] initial = some a
    rw [runSchedule_singleton]
    exact left.ran
  · change runSchedule [new] initial = some b
    rw [runSchedule_singleton]
    simpa only [Invocation.run, FP.Structural.exec, newSeed] using right.ran
  · intro channel j _
    have onlyOutput : channel = (0 : Fin 1) := Fin.eq_zero channel
    subst channel
    change TileIndex [512] at j
    have index : TileShape.linearIndex [512] j = j.1.val := by
      simp only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero]
    change mapCell id (a.mem "out" (TileShape.linearIndex [512] j)) =
      mapCell id (b.mem "out" (TileShape.linearIndex [512] j))
    rw [index]
    exact congrArg (mapCell id) (output j.1.val j.1.isLt)
  · intro q i outside
    exact (leftFrame q i (outsideOriginal outside)).trans
      (congrFun (congrFun (Invocation.initial_mem old initial) q) i)
  · intro q i outside
    exact (rightFrame q i (outsideCandidate outside)).trans
      (congrFun (congrFun (Invocation.initial_mem old initial) q) i)

#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.FixedModel

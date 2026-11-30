import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.LaunchBounds
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Contract

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.FixedModel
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

/-- The exact FP equivalence obligation for the two fixed kernels. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D


open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000

/-- The four reference slices and batched candidate use the same typed
momentum, normalization and ten FP polynomial updates in each slice. -/
specification fp_equivalence (rest : Algebra Carrier) (Allowed : (IO.FP.io Carrier).Inputs → Prop)
    (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) Allowed D R := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ limits valid initial _
  let M := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest
  let old : Invocation Carrier := {kernel := Kernels.original, backend := M, pids := fun _ => 0}
  let new : Invocation Carrier := {kernel := Kernels.candidate, backend := M, pids := fun _ => 0}
  let seed := old.initial initial
  have sameSeed : new.initial initial = seed := rfl
  obtain ⟨fits,outsideFit⟩ := LaunchBounds.capacities limits vals valid
  obtain ⟨a,b,l,r,oldFrame,newFrame,reads⟩ := Execution.execute rest limits fits outsideFit seed
  refine ⟨?_,?_,a,b,?_,?_,?_,?_,?_⟩
  · change ScheduleSafe limits [old] initial
    rw [scheduleSafe_singleton]
    exact l.safe
  · change ScheduleSafe limits [new] initial
    rw [scheduleSafe_singleton]
    simpa only [sameSeed] using r.safe
  · change runSchedule [old] initial = some a
    rw [runSchedule_singleton]
    exact l.ran
  · change runSchedule [new] initial = some b
    rw [runSchedule_singleton]
    simpa only [Invocation.run,FP.Structural.exec,sameSeed] using r.ran
  · intro o j _
    have singleton : o = (0 : Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [131072] at j
    have addr : TileShape.linearIndex [131072] j = j.1.val := by
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    change mapCell id (a.mem "out" (TileShape.linearIndex [131072] j)) =
      mapCell id (b.mem "out" (TileShape.linearIndex [131072] j))
    rw [addr]
    exact congrArg (mapCell id) (reads j.1)
  · intro region offset outside
    exact (oldFrame region offset (LaunchBounds.original_outside outside)).trans
      (congrFun (congrFun (Invocation.initial_mem old initial) region) offset)
  · intro region offset outside
    exact (newFrame region offset (LaunchBounds.candidate_outside outside)).trans
      (congrFun (congrFun (Invocation.initial_mem old initial) region) offset)

#axiomsClean fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.FixedModel

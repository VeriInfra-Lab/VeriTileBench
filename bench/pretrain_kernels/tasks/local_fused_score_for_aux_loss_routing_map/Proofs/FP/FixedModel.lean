import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.IO
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Contract

namespace VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map.FixedModel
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
  outputPrecision := [.fp32]

def candidate {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.candidate, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.fp32]

/-- Equivalence under the displayed input and primitive domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.FusedRouteBias.AuxMap (execute capacities outsideOriginal outsideCandidate)
open VeriTile.Triton.FP.FusedRoute.Exact (selected Value32)
set_option maxRecDepth 27000
set_option maxHeartbeats 20000000

/-- Both checked-in programs select the same experts under the FP32 comparison model. The original integer flags and the candidate Boolean flags produce the same typed output and preserve each exterior memory cell. -/
specification fp_equivalence (rest : Algebra Value32) (Allowed : (IO.FP.io Value32).Inputs→Prop)
    (D : FP.Guarded.Domain Value32) (R : Rules) :
    equivalenceProblem (selected rest) (selected rest) Allowed D R := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds valid initial _
  let old : Invocation Value32 := {kernel := Kernels.original, backend := selected rest, pids:=fun _=>0}
  let new : Invocation Value32 := {kernel := Kernels.candidate, backend := selected rest, pids:=fun _=>0}
  let seed := old.initial initial
  have newSeed : new.initial initial=seed := rfl
  obtain ⟨a,b,proof⟩ :=
    execute rest bounds seed (capacities valid)
  refine ⟨?_,?_,a,b,?_,?_,?_,?_,?_⟩
  · change ScheduleSafe bounds [old] initial
    rw [scheduleSafe_singleton]
    exact proof.reference.safe
  · change ScheduleSafe bounds [new] initial
    rw [scheduleSafe_singleton]
    simpa only [newSeed] using proof.candidate.safe
  · change runSchedule [old] initial=some a
    rw [runSchedule_singleton]
    exact proof.reference.ran
  · change runSchedule [new] initial=some b
    rw [runSchedule_singleton]
    simpa only [Invocation.run,FP.Structural.exec,newSeed] using proof.candidate.ran
  · intro o j _
    have slot : o=(0:Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [32768] at j
    have index : TileShape.linearIndex [32768] j=j.1.val := by
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    change mapCell id (a.mem "out" (TileShape.linearIndex [32768] j)) =
      mapCell id (b.mem "out" (TileShape.linearIndex [32768] j))
    rw [index]
    exact congrArg (mapCell id) (proof.same j.1)
  · intro q i whereOutside
    exact (proof.originalFrame q i (outsideOriginal whereOutside)).trans (congrFun (congrFun (Invocation.initial_mem old initial) q) i)
  · intro q i whereOutside
    exact (proof.candidateFrame q i (outsideCandidate whereOutside)).trans (congrFun (congrFun (Invocation.initial_mem old initial) q) i)

#axiomsClean fp_equivalence
end
end VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map.FixedModel

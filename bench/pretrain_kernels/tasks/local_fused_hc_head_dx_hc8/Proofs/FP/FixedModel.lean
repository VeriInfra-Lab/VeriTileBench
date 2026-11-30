import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.IO
import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Contract

namespace VeriTile.Bench.PretrainKernels.local_fused_hc_head_dx_hc8.FixedModel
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

/-- Unsolved equivalence under the displayed input/rule domains.
Choose primitive models bound to the stated backends before solving this goal. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D


open VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8 (execute capacities outsideOriginal outsideCandidate written31)
open VeriTile.Triton.FP.FA4NativeNorm (model)
open VeriTile.Triton.FP.PermutePair (Word)
set_option maxRecDepth 27000
set_option maxHeartbeats 20000000

/-- The fixed kernels follow the same ordered stages under a common primitive model.
Their scratch buffers use different names. Both launches are safe, agree on every
output cell, and preserve exterior memory. -/
specification fp_equivalence (rest : Algebra Word) (Allowed : (IO.FP.io Word).Inputs→Prop)
    (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) Allowed D R := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds valid initial _
  let old : Invocation Word := {kernel := Kernels.original, backend := model rest, pids:=fun _=>0}
  let new : Invocation Word := {kernel := Kernels.candidate, backend := model rest, pids:=fun _=>0}
  let seed := old.initial initial
  have newSeed : new.initial initial=seed := rfl
  obtain ⟨a,b,l,r,output,leftFrame,rightFrame⟩ :=
    execute rest bounds (capacities valid) seed
  refine ⟨?_,?_,a,b,?_,?_,?_,?_,?_⟩
  · change ScheduleSafe bounds [old] initial
    rw [scheduleSafe_singleton]
    exact l.safe
  · change ScheduleSafe bounds [new] initial
    rw [scheduleSafe_singleton]
    simpa only [newSeed] using r.safe
  · change runSchedule [old] initial=some a
    rw [runSchedule_singleton]
    exact l.ran
  · change runSchedule [new] initial=some b
    rw [runSchedule_singleton]
    simpa only [Invocation.run,FP.Structural.exec,newSeed] using r.ran
  · intro o j _
    have slot : o=(0:Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [134217728] at j
    have index : TileShape.linearIndex [134217728] j=j.1.val := by
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    change mapCell id (a.mem "out" (TileShape.linearIndex [134217728] j)) =
      mapCell id (b.mem "out" (TileShape.linearIndex [134217728] j))
    rw [index]
    exact congrArg (mapCell id) (output j.1.val j.1.isLt)
  · intro q i whereOutside
    exact (leftFrame q i (outsideOriginal whereOutside)).trans (congrFun (congrFun (Invocation.initial_mem old initial) q) i)
  · intro q i whereOutside
    exact (rightFrame q i (outsideCandidate whereOutside)).trans (congrFun (congrFun (Invocation.initial_mem old initial) q) i)

#axiomsClean fp_equivalence
end
end VeriTile.Bench.PretrainKernels.local_fused_hc_head_dx_hc8.FixedModel

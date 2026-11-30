import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingExecution
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingIO
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Contract
namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_demb.FixedModel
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
open VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile.Triton.FP.MLARotary.Prefix (FrameOutside)
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

theorem old_write_declared :
    ∀ p ∈ oldWrites, p ∈ regions.tail := by
  have declared : oldWrites.all (fun x => decide (x ∈ regions.tail)) = Bool.true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp declared p hp)

theorem new_write_declared :
    ∀ p ∈ newWrites, p ∈ regions.tail := by
  have declared : newWrites.all (fun x => decide (x ∈ regions.tail)) = Bool.true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp declared p hp)

/-- Both schedules use the same ordered BF16 head reduction. The remaining
stages agree through the layout permutation and write all 2048 output cells. -/
specification fp_equivalence (rest : Algebra Word) (Allowed : (IO.FP.io Word).Inputs→Prop)
    (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (pairModel rest) (pairModel rest) Allowed D R := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds valid initial _
  let old : Invocation Word := {kernel := Kernels.original, backend := pairModel rest, pids:=fun _=>0}
  let new : Invocation Word := {kernel := Kernels.candidate, backend := pairModel rest, pids:=fun _=>0}
  let seed := old.initial initial
  have newSeed : new.initial initial=seed := rfl
  obtain ⟨a,b,proof⟩ := execute rest bounds seed (capacities valid)
  refine ⟨?_,?_,a,b,?_,?_,?_,?_,?_⟩
  · change ScheduleSafe bounds [old] initial
    rw [scheduleSafe_singleton]
    exact proof.originalTrace.safe
  · change ScheduleSafe bounds [new] initial
    rw [scheduleSafe_singleton]
    simpa only [newSeed] using proof.candidateTrace.safe
  · change runSchedule [old] initial=some a
    rw [runSchedule_singleton]
    exact proof.originalTrace.ran
  · change runSchedule [new] initial=some b
    rw [runSchedule_singleton]
    simpa only [Invocation.run,FP.Structural.exec,newSeed] using proof.candidateTrace.ran
  · intro o j _
    have slot : o=(0:Fin 1) := Fin.eq_zero o
    subst o
    change TileIndex [2048] at j
    have index : TileShape.linearIndex [2048] j=j.1.val := by
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    change mapCell id (a.mem "out" (TileShape.linearIndex [2048] j)) =
      mapCell id (b.mem "out" (TileShape.linearIndex [2048] j))
    rw [index]
    exact congrArg (mapCell id) (proof.same j.1.val j.1.isLt)
  · intro q i exterior
    exact (proof.originalFrame q i (fun p hp=>outside_io exterior p (old_write_declared p hp))).trans
      (congrFun (congrFun (Invocation.initial_mem old initial) q) i)
  · intro q i exterior
    exact (proof.candidateFrame q i (fun p hp=>outside_io exterior p (new_write_declared p hp))).trans
      (congrFun (congrFun (Invocation.initial_mem old initial) q) i)

#axiomsClean old_write_declared
#axiomsClean new_write_declared
#axiomsClean fp_equivalence
end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_demb.FixedModel

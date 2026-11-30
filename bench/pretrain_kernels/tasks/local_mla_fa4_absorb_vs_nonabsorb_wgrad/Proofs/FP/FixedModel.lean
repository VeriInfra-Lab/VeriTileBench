import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Contract
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseWitness
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.FixedModel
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
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)
open SparseUpstream (inputs sample bounds bounded typed)

/-- One admitted upstream element separates the two executions. The reference's
stable softmax yields two half-weight contributions, while the candidate's
rounded log-normalizer yields two unit contributions. Both executions are safe.
The first value-weight gradient has different BF16 bits. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (SparseWitness.referenceBackend rest) (SparseWitness.candidateBackend rest)
      (fun _ => True) D R := by
  intro equal
  obtain ⟨reference, proposed, _, _, oldRun, newRun, lhs, rhs⟩ := SparseWitness.run_witness rest
  have observed := of_equiv
    (original (SparseWitness.referenceBackend rest) (fun _ => True) D)
    (candidate (SparseWitness.candidateBackend rest) (fun _ => True) D)
    R equal inputs ⟨SparseUpstream.admitted, trivial⟩ bounds bounded sample typed
  simp only [observe, original, candidate, SparseWitness.oldJob, SparseWitness.newJob] at oldRun newRun observed
  simp only [oldRun, newRun, Option.map_some] at observed
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0, by decide⟩
  let coord : TileIndex (IO.FP.io Word).outputs[output].shape := ((65536 : Fin 1048576), PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj observed) output) coord
  have active : (IO.FP.io Word).outputMask output inputs coord := trivial
  have addr : (IO.FP.io Word).write output inputs coord = 65536 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active, addr, buf] at cell
  have same := Option.some.inj cell
  rw [lhs, rhs] at same
  simp only [mapCell, mapValue] at same
  have words := congrArg (fun word : Cell Word => (word.read .bf16).bf) same
  exact (show FP.Value.ofBits .bf16 0x3f81 ≠ FP.Value.ofBits .bf16 0x4001 by decide +kernel) words

#axiomsClean fp_inequivalence

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.FixedModel

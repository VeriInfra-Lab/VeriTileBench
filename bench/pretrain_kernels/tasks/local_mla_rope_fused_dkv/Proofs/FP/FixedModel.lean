import bench.pretrain_kernels.tasks.local_mla_rope_fused_dkv.Contract
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dkv.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.FixedModel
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

/-- FP equivalence under the displayed input/rule domains and selected primitive models. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

namespace SourceProof
theorem original_instance : Kernels.original = SourceGraph.source Bool.false := by rfl

theorem candidate_instance : Kernels.candidate = SourceGraph.source Bool.true := by rfl

theorem public_io (α : Type) : IO.FP.io α = SourceGraph.io α := by rfl
end SourceProof

/-- All declared BF16 input values are negative zero. The original copies it;
the candidate sums it with positive-zero padding and writes positive zero.
The typed IO observes the stored words, so these outputs differ. Both complete
executions are safe and successful. The displayed primitive software profile
uses genuine same-format copies, cross-format word casts, zero literals and
nearest-even BF16 addition. Other primitive fields are unused; no native
backend or empirical arithmetic assumption is claimed. -/
theorem fp_counterexample (rest : Algebra SourceGraph.Carrier) :
    ∃ vals : (IO.FP.io SourceGraph.Carrier).Inputs, IO.FP.admissible vals ∧
    ∃ bounds initial left right,
      (IO.FP.io SourceGraph.Carrier).InBounds bounds vals ∧
      (IO.FP.io SourceGraph.Carrier).InputCells vals initial ∧
      ScheduleSafe bounds [{kernel := Kernels.original,backend := SourceGraph.model rest,pids := fun _ => 0}] initial ∧
      ScheduleSafe bounds [{kernel := Kernels.candidate,backend := SourceGraph.model rest,pids := fun _ => 0}] initial ∧
      runSchedule [{kernel := Kernels.original,backend := SourceGraph.model rest,pids := fun _ => 0}] initial = some left ∧
      runSchedule [{kernel := Kernels.candidate,backend := SourceGraph.model rest,pids := fun _ => 0}] initial = some right ∧
      ∃ offset < 98304, left.mem "out" offset ≠ right.mem "out" offset := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := SourceGraph.witness_outputs rest
  refine ⟨SourceGraph.witnessVals,trivial,SourceGraph.witnessBounds,
    SourceGraph.witnessState,left,right,SourceGraph.witness_in_bounds,SourceGraph.witness_input_cells,
    SourceGraph.witness_safe rest Bool.false,SourceGraph.witness_safe rest Bool.true,leftRun,rightRun,
    0,by decide,?_⟩
  rw [leftCell,rightCell]
  exact SourceGraph.output_distinct

/-- A complete input/output witness refutes the existing bit-observed FP
relation. The witness is permitted by its unchanged input domain. -/
refutation fp_inequivalence (rest : Algebra SourceGraph.Carrier)
    (D : FP.Guarded.Domain SourceGraph.Carrier) (R : Rules) :
    equivalenceProblem (SourceGraph.model rest) (SourceGraph.model rest) (fun _ => True) D R := by
  exact SourceGraph.inequivalent rest D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dkv.FixedModel

import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_dx.Contract
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_dx.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.FixedModel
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
theorem public_admissible (α : Type) : @IO.FP.admissible α = @SourceGraph.admissible α := by rfl
end SourceProof

/-- Every BF16 parameter0 cell is 2^-70 and input0 cell is -2^-70. The
source BF16 multiplication by the cast 0.02 literal is certified, as are all
640 ordered FP32 products and additions. The dots narrow to negative zero;
the original padding/add graph writes positive zero at output zero, while the
candidate concatenation preserves negative zero. Both unchanged full programs
execute safely under the canonical IO and original input conditions. This
strict stored-word witness does not reject a two-gates numerical admission or
assert native tensor-core conformance. -/
theorem fp_counterexample (rest : Algebra SourceGraph.Carrier) :
    ∃ vals : (IO.FP.io SourceGraph.Carrier).Inputs, IO.FP.admissible vals ∧
    ∃ bounds initial left right,
      (IO.FP.io SourceGraph.Carrier).InBounds bounds vals ∧
      (IO.FP.io SourceGraph.Carrier).InputCells vals initial ∧
      ScheduleSafe bounds [{kernel := Kernels.original,backend := SourceGraph.model rest,pids := fun _ => 0}] initial ∧
      ScheduleSafe bounds [{kernel := Kernels.candidate,backend := SourceGraph.model rest,pids := fun _ => 0}] initial ∧
      runSchedule [{kernel := Kernels.original,backend := SourceGraph.model rest,pids := fun _ => 0}] initial = some left ∧
      runSchedule [{kernel := Kernels.candidate,backend := SourceGraph.model rest,pids := fun _ => 0}] initial = some right ∧
      ∃ offset < 524288, left.mem "out" offset ≠ right.mem "out" offset := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := SourceGraph.witness_outputs rest
  refine ⟨SourceGraph.witnessVals,SourceGraph.witness_admissible,SourceGraph.witnessBounds,
    SourceGraph.witnessState,left,right,SourceGraph.witness_in_bounds,SourceGraph.witness_input_cells,
    SourceGraph.witness_safe rest Bool.false,SourceGraph.witness_safe rest Bool.true,leftRun,rightRun,
    0,by decide,?_⟩
  rw [leftCell,rightCell]
  exact SourceGraph.output_distinct

/-- A complete safe source execution and typed output witness refutes the
existing bit-observed FP judgment under the displayed strict software model. -/
refutation fp_inequivalence (rest : Algebra SourceGraph.Carrier)
    (D : FP.Guarded.Domain SourceGraph.Carrier) (R : Rules) :
    equivalenceProblem (SourceGraph.model rest) (SourceGraph.model rest) (fun _ => True) D R := by
  exact SourceGraph.inequivalent rest D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → SourceGraph.Carrier := Sum.inr

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra SourceGraph.Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain SourceGraph.Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (SourceGraph.model rest) D :=
  ExactFP32Addition.excludes_of_embedding R (SourceGraph.model rest) D
    fp32Operand (by intro x y h; cases h; rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.FixedModel

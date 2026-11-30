import VeriTile.Triton.Float.ScalarArithmeticLaws
import bench.bug_detection.tasks.ben_chunked_reduction.Contract
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.Witness

namespace VeriTile.Bench.BugDetection.ben_chunked_reduction
open VeriTile Triton
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open FP.Structural
open scoped VeriTile.Spec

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

set_option maxRecDepth 14000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

namespace SourceProof
theorem original_instance : Kernels.original=VeriTile.Triton.FP.ChunkedReduction.fixedSource Bool.false := by rfl
theorem candidate_instance : Kernels.candidate=VeriTile.Triton.FP.ChunkedReduction.fixedSource Bool.true := by rfl
theorem public_io {α : Type} : IO.FP.io α=VeriTile.Triton.FP.ChunkedReduction.io α := by rfl
theorem public_admissible {α : Type} : @IO.FP.admissible α=@VeriTile.Triton.FP.ChunkedReduction.admissible α := by rfl
end SourceProof

/-- Adding 2047 unit squares after 4096 squared repeatedly rounds
back to the same FP32 value. The reversed chunk order preserves seven
small sums and changes the first BF16 output in the complete launch. -/
theorem fp_counterexample (rest : Algebra VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Carrier) :
    counterexampleProblem (VeriTile.Triton.FP.ChunkedReduction.model rest) (VeriTile.Triton.FP.ChunkedReduction.model rest) (fun _=>True) := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := VeriTile.Triton.FP.ChunkedReduction.witness_outputs rest
  refine ⟨VeriTile.Triton.FP.ChunkedReduction.witnessVals,trivial,trivial,VeriTile.Triton.FP.ChunkedReduction.witnessBounds,
    VeriTile.Triton.FP.ChunkedReduction.witnessState,left,right,VeriTile.Triton.FP.ChunkedReduction.witness_in_bounds,VeriTile.Triton.FP.ChunkedReduction.witness_input_cells,
    VeriTile.Triton.FP.ChunkedReduction.witness_safe rest Bool.false,VeriTile.Triton.FP.ChunkedReduction.witness_safe rest Bool.true,leftRun,rightRun,
    0,by decide,?_⟩
  rw [leftCell,rightCell]
  exact VeriTile.Triton.FP.ChunkedReduction.output_distinct

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
#axiomsClean fp_counterexample
/-- The rounded witness cannot interpret FP32 ADD-ASSOC on its finite values
2^24, 1 and 1: the two parenthesizations return 2^24 and 2^24 + 2. -/
theorem witness_excludes_admitted_model (R : FP.ScalarArithmetic.Rules)
    (rest : Algebra ben_mask_add_vs_fill.SourceGraph.Carrier)
    (D : FP.Guarded.Domain ben_mask_add_vs_fill.SourceGraph.Carrier)
    (bigFinite : D .finite (ben_mask_add_vs_fill.SourceGraph.value32 FP.ChunkedReduction.largeSquare))
    (oneFinite : D .finite (ben_mask_add_vs_fill.SourceGraph.value32 ben_mask_add_vs_fill.SourceGraph.one32)) :
    ¬ FP.Guarded.Models R.assumptions (FP.ChunkedReduction.model rest) D := by
  intro models
  have assoc := FP.ScalarArithmetic.add_assoc R _ D models FP.ChunkedReduction.witnessState
    _ _ _ bigFinite oneFinite oneFinite
  have addWord (a b : ben_mask_add_vs_fill.SourceGraph.Carrier) :
      (FP.ScalarArithmetic.add (FP.ChunkedReduction.model rest) a b).2 =
        FP.add .ieeeValue a.2 b.2 := rfl
  have word32 (x : FP.Value .fp32) : (ben_mask_add_vs_fill.SourceGraph.value32 x).2 = x := rfl
  have same := congrArg Prod.snd assoc
  simp only [addWord, word32] at same
  have different : FP.add .ieeeValue (FP.add .ieeeValue FP.ChunkedReduction.largeSquare
      ben_mask_add_vs_fill.SourceGraph.one32) ben_mask_add_vs_fill.SourceGraph.one32 ≠
    FP.add .ieeeValue FP.ChunkedReduction.largeSquare (FP.add .ieeeValue
      ben_mask_add_vs_fill.SourceGraph.one32 ben_mask_add_vs_fill.SourceGraph.one32) := by decide +kernel
  exact different same

#axiomsClean witness_excludes_admitted_model

end
end VeriTile.Bench.BugDetection.ben_chunked_reduction

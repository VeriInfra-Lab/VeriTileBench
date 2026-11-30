import bench.bug_detection.ScalarRuleDomain
import bench.bug_detection.ExactFP32Addition

namespace VeriTile.Bench.ScalarRuleDomain
open VeriTile Triton FP.Structural

/-- Every strictFP32 adapter preserves exact word literals and rounded
addition, irrespective of its dot, reduction and other primitive fields. -/
theorem strictFP32_excludes_admission (ops : Algebra (FP.Value .fp32))
    (R : FP.ScalarArithmetic.Rules) :
    ¬ Models R.assumptions (FP.Software.strictFP32 ops) := by
  intro model
  let M := FP.Software.strictFP32 ops
  apply ExactFP32Addition.excludes_of_embedding R M (domain M) id Function.injective_id
    (fun _ _ => rfl) _ _ model.laws
  · refine ⟨ExactFP32Addition.big, ?_, rfl⟩
    change ExactFP32Addition.big.toRat?.isSome = true
    decide +kernel
  · refine ⟨ExactFP32Addition.one, ?_, rfl⟩
    change ExactFP32Addition.one.toRat?.isSome = true
    decide +kernel

#axiomsClean strictFP32_excludes_admission
end VeriTile.Bench.ScalarRuleDomain

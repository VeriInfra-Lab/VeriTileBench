import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.IO

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
noncomputable section

structure ExecutionProfile where
  Carrier : Type
  inhabited : Inhabited Carrier
  M : Algebra Carrier
  decode : Carrier → ℝ

attribute [instance] ExecutionProfile.inhabited

def runtime (e : ExecutionProfile) : AdmittedKernelPair.Runtime where
  Carrier := e.Carrier
  inhabited := inferInstance
  backend := e.M
  io := IO.FP.io e.Carrier
  admissible := fun vals => IO.FP.admissible vals ∧ IO.FP.metadataAdmissible e.decode vals

def original : AdmittedKernelPair.Program runtime where
  kernel := Kernels.original
  outputPrecision := [.bf16]

def candidate : AdmittedKernelPair.Program runtime where
  kernel := Kernels.candidate
  outputPrecision := [.bf16]

abbrev Rules := FP.ScalarArithmetic.Rules

/-- The fixed-model witness uses one backend and the routing metadata decoder.
A counterexample here must also exhibit its shared interpretation of R. -/
def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded

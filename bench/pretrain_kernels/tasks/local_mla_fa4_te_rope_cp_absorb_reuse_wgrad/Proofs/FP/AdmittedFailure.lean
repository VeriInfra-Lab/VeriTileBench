import bench.bug_detection.AdmittedScalarModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.Proofs.FP.DeclaredPorts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.Proofs.FP.Failure

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.AdmittedFailure
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.Examples.StableLogSumExpUnconditional.Model
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

/-- Preserve the input tags and integer metadata while projecting floating
words onto the FP32 carrier of the certified interpretation. -/
def vals : (IO.FP.io Number).Inputs := fun i j =>
  mapValue Word.f32 _ (FPWitness.vals i j)

def sample : State Number :=
  {initial with mem := fun region addr => mapCell Word.f32 (FPWitness.sample.mem region addr)}

theorem inputs : (IO.FP.io Number).InputCells vals sample := by
  intro i j active
  have cell := congrArg (mapCell Word.f32) (FPWitness.inputs i j active)
  fin_cases i <;> exact cell

theorem admissible : IO.FP.admissible vals := FPWitness.admissible

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.AdmittedFailure

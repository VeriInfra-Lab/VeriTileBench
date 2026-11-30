import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.Metadata
import bench.bug_detection.AdmittedScalarModel
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.WitnessIO
import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Proofs.FP.ReferenceFailure

namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs.AdmittedFailure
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

theorem bounded : (IO.FP.io Number).InBounds FPWitness.bounds vals :=
  FPWitness.in_bounds

def decode (x : Number) : ℝ := (x.toRat?.getD 0 : ℝ)

theorem permitted : IO.FP.metadataAdmissible decode vals := metadata

end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs.AdmittedFailure

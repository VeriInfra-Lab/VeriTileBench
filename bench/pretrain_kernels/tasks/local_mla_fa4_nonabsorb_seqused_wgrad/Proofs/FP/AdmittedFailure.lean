import bench.bug_detection.AdmittedScalarModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_wgrad.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_wgrad.Proofs.FP.ExecutionFailure

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.AdmittedFailure
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.Examples.StableLogSumExpUnconditional.Model
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

/-- Preserve the input tags and integer metadata while projecting floating
words onto the FP32 carrier of the certified interpretation. -/
def vals : (IO.FP.io Number).Inputs := fun i j =>
  mapValue Word.f32 _ (SequsedWitness.vals i j)

def sample : State Number :=
  {initial with mem := fun region addr => mapCell Word.f32 (SequsedWitness.sample.mem region addr)}

theorem inputs : (IO.FP.io Number).InputCells vals sample := by
  intro i j active
  fin_cases i <;> rfl

theorem bounded : (IO.FP.io Number).InBounds SequsedWitness.bounds vals :=
  SequsedWitness.in_bounds

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.AdmittedFailure

import bench.bug_detection.AdmittedScalarModel
import bench.bug_detection.tasks.ben_grouped_moe.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_grouped_moe.Proofs.FP.CandidateFailure

namespace VeriTile.Bench.BugDetection.ben_grouped_moe.AdmittedFailure
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Bench.Examples.StableLogSumExpUnconditional.Model
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

/-- Preserve the input tags and integer metadata while projecting floating
words onto the FP32 carrier of the certified interpretation. -/
def vals : (IO.FP.io Number).Inputs := fun i j =>
  mapValue (Prod.snd : Carrier → Number) _ (FPWitness.vals i j)

def sample : State Number :=
  {initial with mem := fun region addr => mapCell (Prod.snd : Carrier → Number) (FPWitness.sample.mem region addr)}

theorem inputs : (IO.FP.io Number).InputCells vals sample := by
  intro i j active
  have cell := congrArg (mapCell (Prod.snd : Carrier → Number)) (FPWitness.typed i j active)
  fin_cases i <;> exact cell

theorem bounded : (IO.FP.io Number).InBounds FPWitness.bounds vals :=
  FPWitness.bounded

end
end VeriTile.Bench.BugDetection.ben_grouped_moe.AdmittedFailure

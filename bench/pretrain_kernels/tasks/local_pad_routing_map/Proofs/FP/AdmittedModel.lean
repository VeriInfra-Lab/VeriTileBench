import bench.bug_detection.AdmittedScalarModel
import bench.pretrain_kernels.tasks.local_pad_routing_map.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_pad_routing_map.AdmittedModel
open VeriTile Triton FP.Structural
open VeriTile.Bench.Examples.StableLogSumExpUnconditional.Model
noncomputable section

def machine := FP.Software.strictFP32 (SourceGraph.model rest)

theorem preserves_cast : SourceGraph.model machine = machine := by
  unfold machine SourceGraph.model FP.Software.strictFP32 FP.Software.scalarFP32
  congr 1
  case e_fromInt =>
    funext p z
    dsimp only
    split <;> rfl
  case e_cast =>
    funext p src dst x
    cases src <;> cases dst <;> simp

#axiomsClean preserves_cast
end
end VeriTile.Bench.PretrainKernels.local_pad_routing_map.AdmittedModel

import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Certificates
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Profile
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Triton.FP.ScaleInGemm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32 expResidual)
noncomputable section

abbrev base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model

/-- Both observed nonzero exponential inputs have nearest-FP32
midpoint certificates. The ordinary IEEE zero and infinity cases
are inherited from the shared attention software profile. -/
def model (rest : Algebra Carrier) : Algebra Carrier :=
  let original := base rest
  {original with unary := fun p op a => match op with
    | .exp => if a.2=afterScore then value32 afterExp
      else if a.2=beforeScore then value32 beforeExp else original.unary p op a
    | _ => original.unary p op a }

end
end VeriTile.Triton.FP.ScaleInGemm

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.WitnessIO
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 33000000

theorem check_region_fits :
    regionSizes.all (fun entry => decide (entry.2 ≤ bounds entry.1)) = Bool.true := by
  decide +kernel

theorem witness_fits : Fits bounds := by
  intro r n listed
  exact of_decide_eq_true (List.all_eq_true.mp check_region_fits (r,n) listed)

#axiomsClean witness_fits
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

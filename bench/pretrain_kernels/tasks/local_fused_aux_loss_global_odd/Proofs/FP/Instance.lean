import bench.pretrain_kernels.tasks.local_fused_aux_loss_global_odd.Contract
import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss_global_odd
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace SourceProof
open VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph

def coefficient : Rat := 12666132155889689 / 1000000000000000000000000

theorem decimal_literal : (coefficient : ℝ) = 0.000000012666132155889689 := by
  norm_num [coefficient]

theorem scale : ScaleLaw coefficient := by
  constructor
  · norm_num [coefficient]
  all_goals decide +kernel

theorem original_instance : Kernels.original = source Bool.false 513 128 17 coefficient := by
  change Kernels.original = VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph.Kernels.original 513 128 (coefficient : ℝ)
  rw [decimal_literal]
  rfl

theorem candidate_instance : Kernels.candidate = source Bool.true 513 128 17 coefficient := by
  change Kernels.candidate = VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph.Kernels.candidate 513 128 17 (coefficient : ℝ)
  rw [decimal_literal]
  rfl

theorem public_io {α : Type} : IO.FP.io α = io 513 128 α := by rfl

theorem public_admissible {α : Type} :
    @IO.FP.admissible α = @admissible α 513 128 := by rfl
end SourceProof

#axiomsClean SourceProof.decimal_literal
#axiomsClean SourceProof.scale
#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible

end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss_global_odd

import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.InputWitness
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.InputCapacities

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

theorem sample_bounds : interface.InBounds bounds sample := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    exact if_neg outside
  · intro i j _
    exact (TileShape.linearIndex_lt _ j).trans_le (channels_bounded.1 i)
  · intro o j _
    exact (TileShape.linearIndex_lt _ j).trans_le (channels_bounded.2 o)
  · intro k j _
    exact (TileShape.linearIndex_lt _ j).trans_le (scratch_bounded k)

#axiomsClean sample_bounds
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

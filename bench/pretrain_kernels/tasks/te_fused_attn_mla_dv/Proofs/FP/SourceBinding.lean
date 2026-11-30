import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Source
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Source
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

abbrev valueOriginal8 := VeriTile.Triton.FP.TEMlaPair.Value.original8

abbrev valueOriginal9 := VeriTile.Triton.FP.TEMlaPair.Value.original9

theorem value_original_source :
    VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.Kernels.original.surfaceBody =
    (original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++
      original3.surfaceBody ++ original4.surfaceBody ++ original5.surfaceBody ++
      original6.surfaceBody ++ original7.surfaceBody ++ valueOriginal8.surfaceBody ++
      valueOriginal9.surfaceBody) := rfl

#axiomsClean value_original_source

abbrev valueCandidate8 := VeriTile.Triton.FP.TEMlaPair.Value.candidate8

abbrev valueCandidate9 := VeriTile.Triton.FP.TEMlaPair.Value.candidate9

theorem value_candidate_source :
    VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.Kernels.candidate.surfaceBody =
    (candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++
      candidate3.surfaceBody ++ candidate4.surfaceBody ++ candidate5.surfaceBody ++
      candidate6.surfaceBody ++ candidate7.surfaceBody ++ valueCandidate8.surfaceBody ++
      valueCandidate9.surfaceBody) := rfl

#axiomsClean value_candidate_source

end
end VeriTile.Triton.FP.TEMlaPair.Forward

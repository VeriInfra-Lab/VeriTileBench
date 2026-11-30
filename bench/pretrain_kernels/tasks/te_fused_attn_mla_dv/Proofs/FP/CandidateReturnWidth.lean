import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.SourceBinding
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
def valueCandidate9Width (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vbmm_2_ptr) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(16384)) % $(4)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem valueCandidate9_width : (valueCandidate9Width 131072).surfaceBody=valueCandidate9.surfaceBody := rfl
end
end VeriTile.Triton.FP.TEMlaPair.Forward

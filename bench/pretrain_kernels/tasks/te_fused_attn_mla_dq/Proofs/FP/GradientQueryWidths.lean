import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.SourceBinding
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 9500000

def queryOriginal13Width (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vbmm_3_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + (((z / $(192)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem queryOriginal13_width : (queryOriginal13Width 196608).surfaceBody = queryOriginal13.surfaceBody := rfl

def queryCandidate13Width (n : Nat) : ComputeKernel :=
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r13_z = tl.arange($(n))
    r13_value = tl.load($(candidate_vbmm_3_ptr) + ((((r13_z / $(98304)) % $(2)) * $(98304)) + (((r13_z / $(24576)) % $(4)) * $(24576)) + (((r13_z / $(192)) % $(128)) * $(192)) + (r13_z % $(192))), dtype=tl.float32)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(n)])
    tl.store($(candidate_vto_copy_4_ptr) + r13_z, r13_value)
  }

theorem queryCandidate13_width : (queryCandidate13Width 196608).surfaceBody = queryCandidate13.surfaceBody := rfl

def queryCandidate14Width (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vto_copy_4_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + (((z / $(192)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem queryCandidate14_width : (queryCandidate14Width 196608).surfaceBody = queryCandidate14.surfaceBody := rfl

end
end VeriTile.Triton.FP.TEMlaPair.Forward

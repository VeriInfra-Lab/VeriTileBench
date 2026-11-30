import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.SourceBinding
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 9500000

def keyOriginal13Width (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vbmm_3_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + ((z % $(192)) * $(128)) + ((z / $(192)) % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem keyOriginal13_width : (keyOriginal13Width 196608).surfaceBody = keyOriginal13.surfaceBody := rfl

def keyCandidate13Width (n : Nat) : ComputeKernel :=
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r13_z = tl.arange($(n))
    r13_value = tl.load($(candidate_vbmm_3_ptr) + ((((r13_z / $(98304)) % $(2)) * $(98304)) + (((r13_z / $(24576)) % $(4)) * $(24576)) + ((r13_z % $(192)) * $(128)) + ((r13_z / $(192)) % $(128))), dtype=tl.float32)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(n)])
    tl.store($(candidate_vto_copy_4_ptr) + r13_z, r13_value)
  }

theorem keyCandidate13_width : (keyCandidate13Width 196608).surfaceBody = keyCandidate13.surfaceBody := rfl

def keyCandidate14Width (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vto_copy_4_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + (((z / $(192)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem keyCandidate14_width : (keyCandidate14Width 196608).surfaceBody = keyCandidate14.surfaceBody := rfl

end
end VeriTile.Triton.FP.TEMlaPair.Forward

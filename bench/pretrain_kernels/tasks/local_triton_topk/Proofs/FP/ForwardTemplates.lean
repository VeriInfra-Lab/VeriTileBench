import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchSource

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton
noncomputable section
set_option maxHeartbeats 5000000

def forwardGatherWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vgather_ptr : RegionName := scratch.gathered
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.load($(input0_ptr) + ((((r5_z / $(8)) % $(256)) * $(4096)) + (tl.load($(vsort_index_ptr) + ((((r5_z / $(8)) % $(256)) * $(4096)) + (r5_z % $(8))), dtype=tl.int64) % $(4096))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vgather_ptr) + r5_z, r5_value)
  }

theorem gather_source (d : Scratch) :
    (forwardGather d).surfaceBody=(forwardGatherWidth 2048 d).surfaceBody := rfl


end
end VeriTile.Triton.FP.StableTopKScratch

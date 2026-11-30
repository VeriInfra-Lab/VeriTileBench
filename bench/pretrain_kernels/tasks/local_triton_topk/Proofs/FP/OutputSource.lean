import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchSource

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton
noncomputable section

def outputCopy (r : RegionName) (width : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(256*width))
    value = tl.load($(r) + ((((z / $(width)) % $(256)) * $(width)) + (z % $(width))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(256*width)])
    tl.store($(out_ptr) + z, value)
  }

theorem forward_copy_code (d : Scratch) :
    (forwardOutput d).surfaceBody=(outputCopy d.gathered 8).surfaceBody := rfl

theorem backward_copy_code (d : Scratch) :
    (backwardOutput d).surfaceBody=(outputCopy d.scattered 4096).surfaceBody := rfl

end
end VeriTile.Triton.FP.StableTopKScratch

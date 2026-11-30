import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.IO
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.BufferBounds

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 20000000

private abbrev io := IO.FP.io Word

private def regionSizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun c => (c.buf, c.shape.headD 0)

def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (regionSizes.lookup r).getD 0 else 0

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.BufferBounds

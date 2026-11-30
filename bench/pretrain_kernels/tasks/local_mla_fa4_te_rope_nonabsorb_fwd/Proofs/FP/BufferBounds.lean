import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.IO
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section

private abbrev io := IO.FP.io Word

private def regionSizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun channel => (channel.buf, channel.shape.headD 0)

def bounds (region : RegionName) : Nat :=
  if region ∈ io.buffers then (regionSizes.lookup region).getD 0 else 0

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds

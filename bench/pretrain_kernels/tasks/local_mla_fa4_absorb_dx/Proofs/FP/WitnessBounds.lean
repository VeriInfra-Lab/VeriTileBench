import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.IO
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.WitnessBounds

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section

private abbrev io := IO.FP.io Word

private def regionSizes : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map fun c => (c.buf, c.shape.headD 0)

def bounds (r : RegionName) : Nat :=
  if r ∈ io.buffers then (regionSizes.lookup r).getD 0 else 0

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.WitnessBounds

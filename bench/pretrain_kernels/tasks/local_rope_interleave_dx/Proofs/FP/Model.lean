import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section

abbrev dotModel := @VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model Word
abbrev dotScalar := @VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar Word

/-- The reference length-one dot uses the existing ordered FP32 software model. -/
def model (rest : Algebra Word) : Algebra Word :=
  dotModel (VeriTile.Triton.FP.PermuteProbabilityPair.model rest)

end
end VeriTile.Triton.FP.RopeInterleaveDXPair

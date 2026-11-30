import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixRelation
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortOutput

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

abbrev sortedCount {α : Type} (eq lt : α→α→Bool) (data : Clean α) : IndexTile α :=
  computeCut (selectedRanks (computeRank eq lt data 4096)) 4096


end
end VeriTile.Triton.FP.StableTopKScratch

import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalEpilogueScatter

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalEpilogueScatter

open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter (source previous scaled mixed updated result execute safe frame word_at)

set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

theorem scaled_exact (g : Fin 4) :
    (source 131072 ("r" ++ toString (g.val * 40 + 37)) g (previous g) (scaled g)
      (mixed g)).surfaceBody = StageSources.originalStages[g.val * 40 + 37]! := by
  fin_cases g <;> rfl

theorem updated_exact (g : Fin 4) :
    (source 131072 ("r" ++ toString (g.val * 40 + 39)) g (mixed g) (updated g)
      (result g)).surfaceBody = StageSources.originalStages[g.val * 40 + 39]! := by
  fin_cases g <;> rfl

attribute [local irreducible] List.finRange

#axiomsClean scaled_exact
#axiomsClean updated_exact

end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalEpilogueScatter

import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.OriginalEpilogueScatter
import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.CandidateEpilogue
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalEpilogueArithmetic

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalEpilogueArithmetic

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueArithmetic (decaySource updateSource decayRun updateRun
  decay_safe update_safe decay_frame update_frame decay_agrees_at update_agrees_at)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalEpilogueScatter (previous scaled mixed updated)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

noncomputable section

def polynomial (g : Fin 4) : RegionName :=
  match g.val with
  | 0 => "vaddmm_19"
  | 1 => "vaddmm_39"
  | 2 => "vaddmm_59"
  | _ => "vaddmm_79"

theorem decay_exact (g : Fin 4) :
    (decaySource 32768 ("r" ++ toString (g.val * 40 + 36)) g
      (previous g) (scaled g)).surfaceBody =
        StageSources.originalStages[g.val * 40 + 36]! := by
  fin_cases g <;> rfl

theorem update_exact (g : Fin 4) :
    (updateSource 32768 ("r" ++ toString (g.val * 40 + 38)) g
      (mixed g) (polynomial g) (updated g)).surfaceBody =
        StageSources.originalStages[g.val * 40 + 38]! := by
  fin_cases g <;> rfl

#axiomsClean decay_exact
#axiomsClean update_exact

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.OriginalEpilogueArithmetic

import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.FirstMomentumScatter
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.SecondMomentum

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumPrefix

open VeriTile Triton

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option pp.maxSteps 2100

theorem original_code :
    (StageSources.originalStages.take 3).flatten =
      (FirstMomentum.originalCode 32768).surfaceBody ++
        ((FirstMomentum.scatterCode 131072).surfaceBody ++ (SecondMomentum.originalCode 32768).surfaceBody) := by
  have parts : (StageSources.originalStages.take 3).flatten =
      StageSources.originalStages[0]! ++
        (StageSources.originalStages[1]! ++ StageSources.originalStages[2]!) := rfl
  exact parts.trans (congrArg₂ List.append FirstMomentum.original_source.symm
    (congrArg₂ List.append FirstMomentum.scatter_source.symm SecondMomentum.original_source.symm))

theorem candidate_code :
    (StageSources.candidateStages.take 2).flatten =
      (FirstMomentum.candidateCode 131072).surfaceBody ++ (SecondMomentum.candidateCode 131072).surfaceBody := by
  have parts : (StageSources.candidateStages.take 2).flatten =
      StageSources.candidateStages[0]! ++ StageSources.candidateStages[1]! := rfl
  exact parts.trans
    (congrArg₂ List.append FirstMomentum.candidate_source.symm SecondMomentum.candidate_source.symm)

#axiomsClean original_code
#axiomsClean candidate_code

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumPrefix

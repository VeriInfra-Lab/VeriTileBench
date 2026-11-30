import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkConcatenation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWidening
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSoftmaxStages

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkTailSource

open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd

set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem original_concat :
    (SinkConcatenation.originalCode 264192).surfaceBody = StageSources.originalStages[59]! := rfl

theorem original_widen :
    (SinkWidening.originalCode 264192).surfaceBody = StageSources.originalStages[60]! := rfl

theorem original_softmax :
    (SinkSoftmaxStages.originalCode 264192).surfaceBody = StageSources.originalStages[61]! := rfl

theorem candidate_first_sink :
    (SinkWidening.candidateFirstCode 8).surfaceBody = StageSources.candidateStages[63]! := rfl

theorem candidate_first_concat :
    (SinkConcatenation.candidateFirstCode 132096).surfaceBody = StageSources.candidateStages[64]! := rfl

theorem candidate_first_softmax :
    (SinkSoftmaxStages.candidateFirstCode 132096).surfaceBody = StageSources.candidateStages[65]! := rfl

theorem candidate_second_sink :
    (SinkWidening.candidateSecondCode 8).surfaceBody = StageSources.candidateStages[76]! := rfl

theorem candidate_second_concat :
    (SinkConcatenation.candidateSecondCode 132096).surfaceBody = StageSources.candidateStages[77]! := rfl

theorem candidate_second_softmax :
    (SinkSoftmaxStages.candidateSecondCode 132096).surfaceBody = StageSources.candidateStages[78]! := rfl

#axiomsClean original_concat
#axiomsClean original_widen
#axiomsClean original_softmax
#axiomsClean candidate_first_sink
#axiomsClean candidate_first_concat
#axiomsClean candidate_first_softmax
#axiomsClean candidate_second_sink
#axiomsClean candidate_second_concat
#axiomsClean candidate_second_softmax

end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkTailSource

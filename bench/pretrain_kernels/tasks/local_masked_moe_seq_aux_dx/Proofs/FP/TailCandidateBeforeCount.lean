import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ExpertScoreSum

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def candidateStage18 (rest : Algebra Word) : Stage rest :=
  stage rest candidate18 (candidateExpertSource 64 "candidate_vmul_1" "candidate_vsum_3") candidateExpert_source
    "candidate_vsum_3" 64 (candidateExpertRun rest 64 "candidate_vmul_1" "candidate_vsum_3")
    (candidateExpert_safe rest 64 "candidate_vmul_1" "candidate_vsum_3" bounds (by decide +kernel) (by decide +kernel))
    (candidateExpert_frame rest 64 "candidate_vmul_1" "candidate_vsum_3")

def candidateBeforeCountSteps (rest : Algebra Word) : List (Stage rest) :=
  [candidateStage18 rest]

#axiomsClean candidateBeforeCountSteps

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CertifiedStage
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate53
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate54
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate55
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate56
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate57
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate58
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate59
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate60
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate61
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate62

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open CounterexampleInputs (bounds model)
open CertifiedStage (Stage dense scalarAction totalAction)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def candidateStage53 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate53.source 512).surfaceBody "candidate_vdiv_2" 512 (Backward.Candidate53.evaluate rest 512)
    (fun s => Backward.Candidate53.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate53.frame rest 512)

def candidateStage54 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate54.source 512).surfaceBody "candidate_vdiv_3" 512 (Backward.Candidate54.evaluate rest 512)
    (fun s => Backward.Candidate54.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate54.frame rest 512)

def candidateStage55 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate55.source 512).surfaceBody "candidate_vneg" 512 (Backward.Candidate55.evaluate rest 512)
    (fun s => Backward.Candidate55.safe rest 512 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate55.frame rest 512)

def candidateStage56 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate56.source 512).surfaceBody "candidate_vmul_17" 512 (Backward.Candidate56.evaluate rest 512)
    (fun s => Backward.Candidate56.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate56.frame rest 512)

def candidateStage57 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate57.source 512).surfaceBody "candidate_vdiv_4" 512 (Backward.Candidate57.evaluate rest 512)
    (fun s => Backward.Candidate57.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate57.frame rest 512)

def candidateStage58 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate58.source 32).surfaceBody "candidate_vsum_13" 32 (Backward.Candidate58.evaluate rest 32)
    (fun s => Backward.Candidate58.safe rest 32 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate58.frame rest 32)

def candidateStage59 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate59.source 512).surfaceBody "candidate_vadd_3" 512 (Backward.Candidate59.evaluate rest 512)
    (fun s => Backward.Candidate59.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate59.frame rest 512)

def candidateStage60 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate60.source 512).surfaceBody "candidate_vsigmoid_backward" 512 (Backward.Candidate60.evaluate rest 512)
    (fun s => Backward.Candidate60.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate60.frame rest 512)

def candidateStage61 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate61.source 512).surfaceBody "candidate_vto_copy_6" 512 (Backward.Candidate61.evaluate rest 512)
    (fun s => Backward.Candidate61.safe rest 512 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate61.frame rest 512)

def candidateStage62 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate62.source 512).surfaceBody "out" 512 (Backward.Candidate62.evaluate rest 512)
    (fun s => Backward.Candidate62.safe rest 512 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate62.frame rest 512)

def candidateGradient (rest : Algebra Word) : List (Stage rest) :=
  [candidateStage53 rest,
   candidateStage54 rest,
   candidateStage55 rest,
   candidateStage56 rest,
   candidateStage57 rest,
   candidateStage58 rest,
   candidateStage59 rest,
   candidateStage60 rest,
   candidateStage61 rest,
   candidateStage62 rest]

theorem candidateGradient_source (rest : Algebra Word) :
    ((StageSources.candidateStages.drop 53).take 10).flatten =
      CertifiedStage.code (candidateGradient rest) := rfl

#axiomsClean candidateGradient_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

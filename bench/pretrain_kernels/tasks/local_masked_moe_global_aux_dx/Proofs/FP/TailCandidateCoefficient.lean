import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CertifiedStage
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate42
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate43
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate44
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate45
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate46
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate47
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate48
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate49
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate50
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate51
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate52

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open CounterexampleInputs (bounds model)
open CertifiedStage (Stage dense scalarAction totalAction)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def candidateStage42 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate42.source 16).surfaceBody "candidate_vsum_11" 16 (Backward.Candidate42.evaluate rest 16)
    (fun s => Backward.Candidate42.safe rest 16 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate42.frame rest 16)

def candidateStage43 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate43.source 16).surfaceBody "candidate_vmul_9" 16 (Backward.Candidate43.evaluate rest 16)
    (fun s => Backward.Candidate43.safe rest 16 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate43.frame rest 16)

def candidateStage44 (rest : Algebra Word) : Stage rest :=
  dense rest Backward.Candidate44.source.surfaceBody "candidate_vsum_12" 1 (Backward.Candidate44.evaluate rest)
    (fun s => Backward.Candidate44.safe rest s bounds (by decide +kernel)  (by decide +kernel))
    (Backward.Candidate44.frame rest)

def candidateStage45 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate45.source 1).surfaceBody "candidate_vmul_10" 1 (Backward.Candidate45.evaluate rest 1)
    (fun s => Backward.Candidate45.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate45.frame rest 1)

def candidateStage46 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate46.source 1).surfaceBody "candidate_vmul_11" 1 (Backward.Candidate46.evaluate rest 1)
    (fun s => Backward.Candidate46.safe rest 1 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate46.frame rest 1)

def candidateStage47 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate47.source 1).surfaceBody "candidate_vreciprocal_1" 1 (Backward.Candidate47.evaluate rest 1)
    (fun s => Backward.Candidate47.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate47.frame rest 1)

def candidateStage48 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate48.source 1).surfaceBody "candidate_vmul_12" 1 (Backward.Candidate48.evaluate rest 1)
    (fun s => Backward.Candidate48.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate48.frame rest 1)

def candidateStage49 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate49.source 1).surfaceBody "candidate_vmul_13" 1 (Backward.Candidate49.evaluate rest 1)
    (fun s => Backward.Candidate49.safe rest 1 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate49.frame rest 1)

def candidateStage50 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate50.source 1).surfaceBody "candidate_vmul_14" 1 (Backward.Candidate50.evaluate rest 1)
    (fun s => Backward.Candidate50.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate50.frame rest 1)

def candidateStage51 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate51.source 16).surfaceBody "candidate_vmul_15" 16 (Backward.Candidate51.evaluate rest 16)
    (fun s => Backward.Candidate51.safe rest 16 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate51.frame rest 16)

def candidateStage52 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate52.source 512).surfaceBody "candidate_vmul_16" 512 (Backward.Candidate52.evaluate rest 512)
    (fun s => Backward.Candidate52.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate52.frame rest 512)

def candidateCoefficient (rest : Algebra Word) : List (Stage rest) :=
  [candidateStage42 rest,
   candidateStage43 rest,
   candidateStage44 rest,
   candidateStage45 rest,
   candidateStage46 rest,
   candidateStage47 rest,
   candidateStage48 rest,
   candidateStage49 rest,
   candidateStage50 rest,
   candidateStage51 rest,
   candidateStage52 rest]

theorem candidateCoefficient_source (rest : Algebra Word) :
    ((StageSources.candidateStages.drop 42).take 11).flatten =
      CertifiedStage.code (candidateCoefficient rest) := rfl

#axiomsClean candidateCoefficient_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CertifiedStage
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardCandidate38

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open CounterexampleInputs (bounds model)
open CertifiedStage (Stage dense scalarAction totalAction)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def candidateStage35 (rest : Algebra Word) : Stage rest :=
  totalAction rest CountSources.candidateGroupSum (by decide +kernel) (by decide +kernel)

def candidateStage36 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .half CountSources.candidateGroupHalf (by decide +kernel) (by decide +kernel)

def candidateStage37 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .clampAtOne CountSources.candidateGroupClamp (by decide +kernel) (by decide +kernel)

def candidateStage38 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Candidate38.source 16).surfaceBody "candidate_vadd_2" 16 (Backward.Candidate38.evaluate rest 16)
    (fun s => Backward.Candidate38.safe rest 16 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Candidate38.frame rest 16)

def candidateStage39 (rest : Algebra Word) : Stage rest :=
  totalAction rest CountSources.candidateCombinedSum (by decide +kernel) (by decide +kernel)

def candidateStage40 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .half CountSources.candidateCombinedHalf (by decide +kernel) (by decide +kernel)

def candidateStage41 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .clampAtOne CountSources.candidateCombinedClamp (by decide +kernel) (by decide +kernel)

def candidateTotals (rest : Algebra Word) : List (Stage rest) :=
  [candidateStage35 rest,
   candidateStage36 rest,
   candidateStage37 rest,
   candidateStage38 rest,
   candidateStage39 rest,
   candidateStage40 rest,
   candidateStage41 rest]

theorem candidateTotals_source (rest : Algebra Word) :
    ((StageSources.candidateStages.drop 35).take 7).flatten =
      CertifiedStage.code (candidateTotals rest) := rfl

#axiomsClean candidateTotals_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

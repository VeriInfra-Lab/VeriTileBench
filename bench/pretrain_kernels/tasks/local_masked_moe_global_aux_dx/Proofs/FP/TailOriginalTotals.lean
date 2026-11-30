import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CertifiedStage
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal37
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal40
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.Ratio
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal43
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal44

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open CounterexampleInputs (bounds model)
open CertifiedStage (Stage dense scalarAction totalAction)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def originalStage35 (rest : Algebra Word) : Stage rest :=
  totalAction rest CountSources.originalGroupSum (by decide +kernel) (by decide +kernel)

def originalStage36 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .half CountSources.originalGroupHalf (by decide +kernel) (by decide +kernel)

def originalStage37 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original37.source 16).surfaceBody "vadd_2" 16 (Backward.Original37.evaluate rest 16)
    (fun s => Backward.Original37.safe rest 16 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original37.frame rest 16)

def originalStage38 (rest : Algebra Word) : Stage rest :=
  totalAction rest CountSources.originalCombinedSum (by decide +kernel) (by decide +kernel)

def originalStage39 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .half CountSources.originalCombinedHalf (by decide +kernel) (by decide +kernel)

def originalStage40 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original40.source 1).surfaceBody "vmul_9" 1 (Backward.Original40.evaluate rest 1)
    (fun s => Backward.Original40.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original40.frame rest 1)

def originalStage41 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .clampAtOne CountSources.originalCombinedClamp (by decide +kernel) (by decide +kernel)

def originalStage42 (rest : Algebra Word) : Stage rest :=
  dense rest Ratio.source.surfaceBody "vdiv_4" 1 (Ratio.evaluate rest)
    (fun s => Ratio.safe rest s bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Ratio.frame rest)

def originalStage43 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original43.source 16).surfaceBody "vdiv_5" 16 (Backward.Original43.evaluate rest 16)
    (fun s => Backward.Original43.safe rest 16 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original43.frame rest 16)

def originalStage44 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original44.source 16).surfaceBody "vmul_10" 16 (Backward.Original44.evaluate rest 16)
    (fun s => Backward.Original44.safe rest 16 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original44.frame rest 16)

def originalStage45 (rest : Algebra Word) : Stage rest :=
  scalarAction rest .clampAtOne CountSources.originalGroupClamp (by decide +kernel) (by decide +kernel)

def originalTotals (rest : Algebra Word) : List (Stage rest) :=
  [originalStage35 rest,
   originalStage36 rest,
   originalStage37 rest,
   originalStage38 rest,
   originalStage39 rest,
   originalStage40 rest,
   originalStage41 rest,
   originalStage42 rest,
   originalStage43 rest,
   originalStage44 rest,
   originalStage45 rest]

theorem originalTotals_source (rest : Algebra Word) :
    ((StageSources.originalStages.drop 35).take 11).flatten =
      CertifiedStage.code (originalTotals rest) := rfl

#axiomsClean originalTotals_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

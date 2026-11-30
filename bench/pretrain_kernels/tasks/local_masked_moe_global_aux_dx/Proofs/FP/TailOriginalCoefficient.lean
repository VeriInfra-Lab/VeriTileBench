import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CertifiedStage
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal46
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal47
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal48
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal49
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal50
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal51
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal52
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal53
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal54
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal55
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal56

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open CounterexampleInputs (bounds model)
open CertifiedStage (Stage dense scalarAction totalAction)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def originalStage46 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original46.source 16).surfaceBody "vsum_11" 16 (Backward.Original46.evaluate rest 16)
    (fun s => Backward.Original46.safe rest 16 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original46.frame rest 16)

def originalStage47 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original47.source 16).surfaceBody "vmul_11" 16 (Backward.Original47.evaluate rest 16)
    (fun s => Backward.Original47.safe rest 16 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original47.frame rest 16)

def originalStage48 (rest : Algebra Word) : Stage rest :=
  dense rest Backward.Original48.source.surfaceBody "vsum_12" 1 (Backward.Original48.evaluate rest)
    (fun s => Backward.Original48.safe rest s bounds (by decide +kernel)  (by decide +kernel))
    (Backward.Original48.frame rest)

def originalStage49 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original49.source 1).surfaceBody "vmul_12" 1 (Backward.Original49.evaluate rest 1)
    (fun s => Backward.Original49.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original49.frame rest 1)

def originalStage50 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original50.source 1).surfaceBody "vmul_13" 1 (Backward.Original50.evaluate rest 1)
    (fun s => Backward.Original50.safe rest 1 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original50.frame rest 1)

def originalStage51 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original51.source 1).surfaceBody "vreciprocal_1" 1 (Backward.Original51.evaluate rest 1)
    (fun s => Backward.Original51.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original51.frame rest 1)

def originalStage52 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original52.source 1).surfaceBody "vmul_14" 1 (Backward.Original52.evaluate rest 1)
    (fun s => Backward.Original52.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original52.frame rest 1)

def originalStage53 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original53.source 1).surfaceBody "vmul_15" 1 (Backward.Original53.evaluate rest 1)
    (fun s => Backward.Original53.safe rest 1 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original53.frame rest 1)

def originalStage54 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original54.source 1).surfaceBody "vmul_16" 1 (Backward.Original54.evaluate rest 1)
    (fun s => Backward.Original54.safe rest 1 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original54.frame rest 1)

def originalStage55 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original55.source 16).surfaceBody "vmul_17" 16 (Backward.Original55.evaluate rest 16)
    (fun s => Backward.Original55.safe rest 16 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original55.frame rest 16)

def originalStage56 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original56.source 512).surfaceBody "vmul_18" 512 (Backward.Original56.evaluate rest 512)
    (fun s => Backward.Original56.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original56.frame rest 512)

def originalCoefficient (rest : Algebra Word) : List (Stage rest) :=
  [originalStage46 rest,
   originalStage47 rest,
   originalStage48 rest,
   originalStage49 rest,
   originalStage50 rest,
   originalStage51 rest,
   originalStage52 rest,
   originalStage53 rest,
   originalStage54 rest,
   originalStage55 rest,
   originalStage56 rest]

theorem originalCoefficient_source (rest : Algebra Word) :
    ((StageSources.originalStages.drop 46).take 11).flatten =
      CertifiedStage.code (originalCoefficient rest) := rfl

#axiomsClean originalCoefficient_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

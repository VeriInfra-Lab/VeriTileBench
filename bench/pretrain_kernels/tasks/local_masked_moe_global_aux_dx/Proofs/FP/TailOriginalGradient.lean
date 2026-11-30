import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CertifiedStage
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal57
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal58
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal59
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal60
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal61
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal62
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal63
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal64
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal65
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.BackwardOriginal66

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open CounterexampleInputs (bounds model)
open CertifiedStage (Stage dense scalarAction totalAction)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def originalStage57 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original57.source 512).surfaceBody "vdiv_6" 512 (Backward.Original57.evaluate rest 512)
    (fun s => Backward.Original57.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original57.frame rest 512)

def originalStage58 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original58.source 512).surfaceBody "vdiv_7" 512 (Backward.Original58.evaluate rest 512)
    (fun s => Backward.Original58.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original58.frame rest 512)

def originalStage59 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original59.source 512).surfaceBody "vneg" 512 (Backward.Original59.evaluate rest 512)
    (fun s => Backward.Original59.safe rest 512 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original59.frame rest 512)

def originalStage60 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original60.source 512).surfaceBody "vmul_19" 512 (Backward.Original60.evaluate rest 512)
    (fun s => Backward.Original60.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original60.frame rest 512)

def originalStage61 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original61.source 512).surfaceBody "vdiv_8" 512 (Backward.Original61.evaluate rest 512)
    (fun s => Backward.Original61.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original61.frame rest 512)

def originalStage62 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original62.source 32).surfaceBody "vsum_13" 32 (Backward.Original62.evaluate rest 32)
    (fun s => Backward.Original62.safe rest 32 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original62.frame rest 32)

def originalStage63 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original63.source 512).surfaceBody "vadd_3" 512 (Backward.Original63.evaluate rest 512)
    (fun s => Backward.Original63.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original63.frame rest 512)

def originalStage64 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original64.source 512).surfaceBody "vsigmoid_backward" 512 (Backward.Original64.evaluate rest 512)
    (fun s => Backward.Original64.safe rest 512 s bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original64.frame rest 512)

def originalStage65 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original65.source 512).surfaceBody "vto_copy_6" 512 (Backward.Original65.evaluate rest 512)
    (fun s => Backward.Original65.safe rest 512 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original65.frame rest 512)

def originalStage66 (rest : Algebra Word) : Stage rest :=
  dense rest (Backward.Original66.source 512).surfaceBody "out" 512 (Backward.Original66.evaluate rest 512)
    (fun s => Backward.Original66.safe rest 512 s bounds (by decide +kernel) (by decide) (by decide +kernel))
    (Backward.Original66.frame rest 512)

def originalGradient (rest : Algebra Word) : List (Stage rest) :=
  [originalStage57 rest,
   originalStage58 rest,
   originalStage59 rest,
   originalStage60 rest,
   originalStage61 rest,
   originalStage62 rest,
   originalStage63 rest,
   originalStage64 rest,
   originalStage65 rest,
   originalStage66 rest]

theorem originalGradient_source (rest : Algebra Word) :
    ((StageSources.originalStages.drop 57).take 10).flatten =
      CertifiedStage.code (originalGradient rest) := rfl

#axiomsClean originalGradient_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Tail

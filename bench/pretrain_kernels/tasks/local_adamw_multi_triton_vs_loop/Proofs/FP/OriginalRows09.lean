import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep0
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep1
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep2
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep3
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep4
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep5
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep6
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep7
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRowStep8

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000

private def writtenRegions : List RegionName :=
  ["vto_copy_9", "vmul_18", "vlerp_9", "vmul_19", "vaddcmul_9", "vsqrt_9", "vdiv_9", "vadd_9", "vaddcdiv_9", "vto_copy_10", "vmul_20", "vlerp_10", "vmul_21", "vaddcmul_10", "vsqrt_10", "vdiv_10", "vadd_10", "vaddcdiv_10", "vto_copy_11", "vmul_22", "vlerp_11", "vmul_23", "vaddcmul_11", "vsqrt_11", "vdiv_11", "vadd_11", "vaddcdiv_11", "vto_copy_12", "vmul_24", "vlerp_12", "vmul_25", "vaddcmul_12", "vsqrt_12", "vdiv_12", "vadd_12", "vaddcdiv_12"]

private theorem source_regions :
    (interface.buffers.drop 84).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows09 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r81", "input0", "vto_copy_9", 4608⟩ rest
      gradient_bound (written_bound "vto_copy_9" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r82", "parameter0", "vmul_18", 4608⟩ rest
      parameter_bound (written_bound "vmul_18" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r83", "vto_copy_9", "vlerp_9"⟩ rest
      (written_bound "vto_copy_9" (by decide +kernel)) (written_bound "vlerp_9" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r84", "vmul_19"⟩ rest
      (written_bound "vmul_19" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r85", "vmul_19", "vto_copy_9", "vaddcmul_9"⟩ rest
      (written_bound "vmul_19" (by decide +kernel)) (written_bound "vto_copy_9" (by decide +kernel)) (written_bound "vaddcmul_9" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r86", "vaddcmul_9", "vsqrt_9"⟩ rest
      (written_bound "vaddcmul_9" (by decide +kernel)) (written_bound "vsqrt_9" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r87", "vsqrt_9", "vdiv_9"⟩ rest
      (written_bound "vsqrt_9" (by decide +kernel)) (written_bound "vdiv_9" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r88", "vdiv_9", "vadd_9"⟩ rest
      (written_bound "vdiv_9" (by decide +kernel)) (written_bound "vadd_9" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r89", "vmul_18", "vlerp_9", "vadd_9", "vaddcdiv_9"⟩ rest
      (written_bound "vmul_18" (by decide +kernel)) (written_bound "vlerp_9" (by decide +kernel)) (written_bound "vadd_9" (by decide +kernel)) (written_bound "vaddcdiv_9" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r90", "input0", "vto_copy_10", 5120⟩ rest
      gradient_bound (written_bound "vto_copy_10" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r91", "parameter0", "vmul_20", 5120⟩ rest
      parameter_bound (written_bound "vmul_20" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r92", "vto_copy_10", "vlerp_10"⟩ rest
      (written_bound "vto_copy_10" (by decide +kernel)) (written_bound "vlerp_10" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r93", "vmul_21"⟩ rest
      (written_bound "vmul_21" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r94", "vmul_21", "vto_copy_10", "vaddcmul_10"⟩ rest
      (written_bound "vmul_21" (by decide +kernel)) (written_bound "vto_copy_10" (by decide +kernel)) (written_bound "vaddcmul_10" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r95", "vaddcmul_10", "vsqrt_10"⟩ rest
      (written_bound "vaddcmul_10" (by decide +kernel)) (written_bound "vsqrt_10" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r96", "vsqrt_10", "vdiv_10"⟩ rest
      (written_bound "vsqrt_10" (by decide +kernel)) (written_bound "vdiv_10" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r97", "vdiv_10", "vadd_10"⟩ rest
      (written_bound "vdiv_10" (by decide +kernel)) (written_bound "vadd_10" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r98", "vmul_20", "vlerp_10", "vadd_10", "vaddcdiv_10"⟩ rest
      (written_bound "vmul_20" (by decide +kernel)) (written_bound "vlerp_10" (by decide +kernel)) (written_bound "vadd_10" (by decide +kernel)) (written_bound "vaddcdiv_10" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r99", "input0", "vto_copy_11", 5632⟩ rest
      gradient_bound (written_bound "vto_copy_11" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r100", "parameter0", "vmul_22", 5632⟩ rest
      parameter_bound (written_bound "vmul_22" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r101", "vto_copy_11", "vlerp_11"⟩ rest
      (written_bound "vto_copy_11" (by decide +kernel)) (written_bound "vlerp_11" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r102", "vmul_23"⟩ rest
      (written_bound "vmul_23" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r103", "vmul_23", "vto_copy_11", "vaddcmul_11"⟩ rest
      (written_bound "vmul_23" (by decide +kernel)) (written_bound "vto_copy_11" (by decide +kernel)) (written_bound "vaddcmul_11" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r104", "vaddcmul_11", "vsqrt_11"⟩ rest
      (written_bound "vaddcmul_11" (by decide +kernel)) (written_bound "vsqrt_11" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r105", "vsqrt_11", "vdiv_11"⟩ rest
      (written_bound "vsqrt_11" (by decide +kernel)) (written_bound "vdiv_11" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r106", "vdiv_11", "vadd_11"⟩ rest
      (written_bound "vdiv_11" (by decide +kernel)) (written_bound "vadd_11" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r107", "vmul_22", "vlerp_11", "vadd_11", "vaddcdiv_11"⟩ rest
      (written_bound "vmul_22" (by decide +kernel)) (written_bound "vlerp_11" (by decide +kernel)) (written_bound "vadd_11" (by decide +kernel)) (written_bound "vaddcdiv_11" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r108", "input0", "vto_copy_12", 6144⟩ rest
      gradient_bound (written_bound "vto_copy_12" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r109", "parameter0", "vmul_24", 6144⟩ rest
      parameter_bound (written_bound "vmul_24" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r110", "vto_copy_12", "vlerp_12"⟩ rest
      (written_bound "vto_copy_12" (by decide +kernel)) (written_bound "vlerp_12" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r111", "vmul_25"⟩ rest
      (written_bound "vmul_25" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r112", "vmul_25", "vto_copy_12", "vaddcmul_12"⟩ rest
      (written_bound "vmul_25" (by decide +kernel)) (written_bound "vto_copy_12" (by decide +kernel)) (written_bound "vaddcmul_12" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r113", "vaddcmul_12", "vsqrt_12"⟩ rest
      (written_bound "vaddcmul_12" (by decide +kernel)) (written_bound "vsqrt_12" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r114", "vsqrt_12", "vdiv_12"⟩ rest
      (written_bound "vsqrt_12" (by decide +kernel)) (written_bound "vdiv_12" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r115", "vdiv_12", "vadd_12"⟩ rest
      (written_bound "vdiv_12" (by decide +kernel)) (written_bound "vadd_12" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r116", "vmul_24", "vlerp_12", "vadd_12", "vaddcdiv_12"⟩ rest
      (written_bound "vmul_24" (by decide +kernel)) (written_bound "vlerp_12" (by decide +kernel)) (written_bound "vadd_12" (by decide +kernel)) (written_bound "vaddcdiv_12" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

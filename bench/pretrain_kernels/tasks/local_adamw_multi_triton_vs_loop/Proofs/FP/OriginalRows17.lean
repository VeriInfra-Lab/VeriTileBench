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
  ["vto_copy_17", "vmul_34", "vlerp_17", "vmul_35", "vaddcmul_17", "vsqrt_17", "vdiv_17", "vadd_17", "vaddcdiv_17", "vto_copy_18", "vmul_36", "vlerp_18", "vmul_37", "vaddcmul_18", "vsqrt_18", "vdiv_18", "vadd_18", "vaddcdiv_18", "vto_copy_19", "vmul_38", "vlerp_19", "vmul_39", "vaddcmul_19", "vsqrt_19", "vdiv_19", "vadd_19", "vaddcdiv_19", "vto_copy_20", "vmul_40", "vlerp_20", "vmul_41", "vaddcmul_20", "vsqrt_20", "vdiv_20", "vadd_20", "vaddcdiv_20"]

private theorem source_regions :
    (interface.buffers.drop 156).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows17 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r153", "input0", "vto_copy_17", 8704⟩ rest
      gradient_bound (written_bound "vto_copy_17" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r154", "parameter0", "vmul_34", 8704⟩ rest
      parameter_bound (written_bound "vmul_34" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r155", "vto_copy_17", "vlerp_17"⟩ rest
      (written_bound "vto_copy_17" (by decide +kernel)) (written_bound "vlerp_17" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r156", "vmul_35"⟩ rest
      (written_bound "vmul_35" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r157", "vmul_35", "vto_copy_17", "vaddcmul_17"⟩ rest
      (written_bound "vmul_35" (by decide +kernel)) (written_bound "vto_copy_17" (by decide +kernel)) (written_bound "vaddcmul_17" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r158", "vaddcmul_17", "vsqrt_17"⟩ rest
      (written_bound "vaddcmul_17" (by decide +kernel)) (written_bound "vsqrt_17" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r159", "vsqrt_17", "vdiv_17"⟩ rest
      (written_bound "vsqrt_17" (by decide +kernel)) (written_bound "vdiv_17" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r160", "vdiv_17", "vadd_17"⟩ rest
      (written_bound "vdiv_17" (by decide +kernel)) (written_bound "vadd_17" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r161", "vmul_34", "vlerp_17", "vadd_17", "vaddcdiv_17"⟩ rest
      (written_bound "vmul_34" (by decide +kernel)) (written_bound "vlerp_17" (by decide +kernel)) (written_bound "vadd_17" (by decide +kernel)) (written_bound "vaddcdiv_17" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r162", "input0", "vto_copy_18", 9216⟩ rest
      gradient_bound (written_bound "vto_copy_18" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r163", "parameter0", "vmul_36", 9216⟩ rest
      parameter_bound (written_bound "vmul_36" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r164", "vto_copy_18", "vlerp_18"⟩ rest
      (written_bound "vto_copy_18" (by decide +kernel)) (written_bound "vlerp_18" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r165", "vmul_37"⟩ rest
      (written_bound "vmul_37" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r166", "vmul_37", "vto_copy_18", "vaddcmul_18"⟩ rest
      (written_bound "vmul_37" (by decide +kernel)) (written_bound "vto_copy_18" (by decide +kernel)) (written_bound "vaddcmul_18" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r167", "vaddcmul_18", "vsqrt_18"⟩ rest
      (written_bound "vaddcmul_18" (by decide +kernel)) (written_bound "vsqrt_18" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r168", "vsqrt_18", "vdiv_18"⟩ rest
      (written_bound "vsqrt_18" (by decide +kernel)) (written_bound "vdiv_18" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r169", "vdiv_18", "vadd_18"⟩ rest
      (written_bound "vdiv_18" (by decide +kernel)) (written_bound "vadd_18" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r170", "vmul_36", "vlerp_18", "vadd_18", "vaddcdiv_18"⟩ rest
      (written_bound "vmul_36" (by decide +kernel)) (written_bound "vlerp_18" (by decide +kernel)) (written_bound "vadd_18" (by decide +kernel)) (written_bound "vaddcdiv_18" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r171", "input0", "vto_copy_19", 9728⟩ rest
      gradient_bound (written_bound "vto_copy_19" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r172", "parameter0", "vmul_38", 9728⟩ rest
      parameter_bound (written_bound "vmul_38" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r173", "vto_copy_19", "vlerp_19"⟩ rest
      (written_bound "vto_copy_19" (by decide +kernel)) (written_bound "vlerp_19" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r174", "vmul_39"⟩ rest
      (written_bound "vmul_39" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r175", "vmul_39", "vto_copy_19", "vaddcmul_19"⟩ rest
      (written_bound "vmul_39" (by decide +kernel)) (written_bound "vto_copy_19" (by decide +kernel)) (written_bound "vaddcmul_19" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r176", "vaddcmul_19", "vsqrt_19"⟩ rest
      (written_bound "vaddcmul_19" (by decide +kernel)) (written_bound "vsqrt_19" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r177", "vsqrt_19", "vdiv_19"⟩ rest
      (written_bound "vsqrt_19" (by decide +kernel)) (written_bound "vdiv_19" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r178", "vdiv_19", "vadd_19"⟩ rest
      (written_bound "vdiv_19" (by decide +kernel)) (written_bound "vadd_19" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r179", "vmul_38", "vlerp_19", "vadd_19", "vaddcdiv_19"⟩ rest
      (written_bound "vmul_38" (by decide +kernel)) (written_bound "vlerp_19" (by decide +kernel)) (written_bound "vadd_19" (by decide +kernel)) (written_bound "vaddcdiv_19" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r180", "input0", "vto_copy_20", 10240⟩ rest
      gradient_bound (written_bound "vto_copy_20" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r181", "parameter0", "vmul_40", 10240⟩ rest
      parameter_bound (written_bound "vmul_40" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r182", "vto_copy_20", "vlerp_20"⟩ rest
      (written_bound "vto_copy_20" (by decide +kernel)) (written_bound "vlerp_20" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r183", "vmul_41"⟩ rest
      (written_bound "vmul_41" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r184", "vmul_41", "vto_copy_20", "vaddcmul_20"⟩ rest
      (written_bound "vmul_41" (by decide +kernel)) (written_bound "vto_copy_20" (by decide +kernel)) (written_bound "vaddcmul_20" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r185", "vaddcmul_20", "vsqrt_20"⟩ rest
      (written_bound "vaddcmul_20" (by decide +kernel)) (written_bound "vsqrt_20" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r186", "vsqrt_20", "vdiv_20"⟩ rest
      (written_bound "vsqrt_20" (by decide +kernel)) (written_bound "vdiv_20" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r187", "vdiv_20", "vadd_20"⟩ rest
      (written_bound "vdiv_20" (by decide +kernel)) (written_bound "vadd_20" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r188", "vmul_40", "vlerp_20", "vadd_20", "vaddcdiv_20"⟩ rest
      (written_bound "vmul_40" (by decide +kernel)) (written_bound "vlerp_20" (by decide +kernel)) (written_bound "vadd_20" (by decide +kernel)) (written_bound "vaddcdiv_20" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

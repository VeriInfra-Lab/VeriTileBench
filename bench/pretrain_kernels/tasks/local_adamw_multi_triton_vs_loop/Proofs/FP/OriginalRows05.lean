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
  ["vto_copy_5", "vmul_10", "vlerp_5", "vmul_11", "vaddcmul_5", "vsqrt_5", "vdiv_5", "vadd_5", "vaddcdiv_5", "vto_copy_6", "vmul_12", "vlerp_6", "vmul_13", "vaddcmul_6", "vsqrt_6", "vdiv_6", "vadd_6", "vaddcdiv_6", "vto_copy_7", "vmul_14", "vlerp_7", "vmul_15", "vaddcmul_7", "vsqrt_7", "vdiv_7", "vadd_7", "vaddcdiv_7", "vto_copy_8", "vmul_16", "vlerp_8", "vmul_17", "vaddcmul_8", "vsqrt_8", "vdiv_8", "vadd_8", "vaddcdiv_8"]

private theorem source_regions :
    (interface.buffers.drop 48).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows05 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r45", "input0", "vto_copy_5", 2560⟩ rest
      gradient_bound (written_bound "vto_copy_5" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r46", "parameter0", "vmul_10", 2560⟩ rest
      parameter_bound (written_bound "vmul_10" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r47", "vto_copy_5", "vlerp_5"⟩ rest
      (written_bound "vto_copy_5" (by decide +kernel)) (written_bound "vlerp_5" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r48", "vmul_11"⟩ rest
      (written_bound "vmul_11" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r49", "vmul_11", "vto_copy_5", "vaddcmul_5"⟩ rest
      (written_bound "vmul_11" (by decide +kernel)) (written_bound "vto_copy_5" (by decide +kernel)) (written_bound "vaddcmul_5" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r50", "vaddcmul_5", "vsqrt_5"⟩ rest
      (written_bound "vaddcmul_5" (by decide +kernel)) (written_bound "vsqrt_5" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r51", "vsqrt_5", "vdiv_5"⟩ rest
      (written_bound "vsqrt_5" (by decide +kernel)) (written_bound "vdiv_5" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r52", "vdiv_5", "vadd_5"⟩ rest
      (written_bound "vdiv_5" (by decide +kernel)) (written_bound "vadd_5" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r53", "vmul_10", "vlerp_5", "vadd_5", "vaddcdiv_5"⟩ rest
      (written_bound "vmul_10" (by decide +kernel)) (written_bound "vlerp_5" (by decide +kernel)) (written_bound "vadd_5" (by decide +kernel)) (written_bound "vaddcdiv_5" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r54", "input0", "vto_copy_6", 3072⟩ rest
      gradient_bound (written_bound "vto_copy_6" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r55", "parameter0", "vmul_12", 3072⟩ rest
      parameter_bound (written_bound "vmul_12" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r56", "vto_copy_6", "vlerp_6"⟩ rest
      (written_bound "vto_copy_6" (by decide +kernel)) (written_bound "vlerp_6" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r57", "vmul_13"⟩ rest
      (written_bound "vmul_13" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r58", "vmul_13", "vto_copy_6", "vaddcmul_6"⟩ rest
      (written_bound "vmul_13" (by decide +kernel)) (written_bound "vto_copy_6" (by decide +kernel)) (written_bound "vaddcmul_6" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r59", "vaddcmul_6", "vsqrt_6"⟩ rest
      (written_bound "vaddcmul_6" (by decide +kernel)) (written_bound "vsqrt_6" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r60", "vsqrt_6", "vdiv_6"⟩ rest
      (written_bound "vsqrt_6" (by decide +kernel)) (written_bound "vdiv_6" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r61", "vdiv_6", "vadd_6"⟩ rest
      (written_bound "vdiv_6" (by decide +kernel)) (written_bound "vadd_6" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r62", "vmul_12", "vlerp_6", "vadd_6", "vaddcdiv_6"⟩ rest
      (written_bound "vmul_12" (by decide +kernel)) (written_bound "vlerp_6" (by decide +kernel)) (written_bound "vadd_6" (by decide +kernel)) (written_bound "vaddcdiv_6" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r63", "input0", "vto_copy_7", 3584⟩ rest
      gradient_bound (written_bound "vto_copy_7" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r64", "parameter0", "vmul_14", 3584⟩ rest
      parameter_bound (written_bound "vmul_14" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r65", "vto_copy_7", "vlerp_7"⟩ rest
      (written_bound "vto_copy_7" (by decide +kernel)) (written_bound "vlerp_7" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r66", "vmul_15"⟩ rest
      (written_bound "vmul_15" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r67", "vmul_15", "vto_copy_7", "vaddcmul_7"⟩ rest
      (written_bound "vmul_15" (by decide +kernel)) (written_bound "vto_copy_7" (by decide +kernel)) (written_bound "vaddcmul_7" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r68", "vaddcmul_7", "vsqrt_7"⟩ rest
      (written_bound "vaddcmul_7" (by decide +kernel)) (written_bound "vsqrt_7" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r69", "vsqrt_7", "vdiv_7"⟩ rest
      (written_bound "vsqrt_7" (by decide +kernel)) (written_bound "vdiv_7" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r70", "vdiv_7", "vadd_7"⟩ rest
      (written_bound "vdiv_7" (by decide +kernel)) (written_bound "vadd_7" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r71", "vmul_14", "vlerp_7", "vadd_7", "vaddcdiv_7"⟩ rest
      (written_bound "vmul_14" (by decide +kernel)) (written_bound "vlerp_7" (by decide +kernel)) (written_bound "vadd_7" (by decide +kernel)) (written_bound "vaddcdiv_7" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r72", "input0", "vto_copy_8", 4096⟩ rest
      gradient_bound (written_bound "vto_copy_8" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r73", "parameter0", "vmul_16", 4096⟩ rest
      parameter_bound (written_bound "vmul_16" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r74", "vto_copy_8", "vlerp_8"⟩ rest
      (written_bound "vto_copy_8" (by decide +kernel)) (written_bound "vlerp_8" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r75", "vmul_17"⟩ rest
      (written_bound "vmul_17" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r76", "vmul_17", "vto_copy_8", "vaddcmul_8"⟩ rest
      (written_bound "vmul_17" (by decide +kernel)) (written_bound "vto_copy_8" (by decide +kernel)) (written_bound "vaddcmul_8" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r77", "vaddcmul_8", "vsqrt_8"⟩ rest
      (written_bound "vaddcmul_8" (by decide +kernel)) (written_bound "vsqrt_8" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r78", "vsqrt_8", "vdiv_8"⟩ rest
      (written_bound "vsqrt_8" (by decide +kernel)) (written_bound "vdiv_8" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r79", "vdiv_8", "vadd_8"⟩ rest
      (written_bound "vdiv_8" (by decide +kernel)) (written_bound "vadd_8" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r80", "vmul_16", "vlerp_8", "vadd_8", "vaddcdiv_8"⟩ rest
      (written_bound "vmul_16" (by decide +kernel)) (written_bound "vlerp_8" (by decide +kernel)) (written_bound "vadd_8" (by decide +kernel)) (written_bound "vaddcdiv_8" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

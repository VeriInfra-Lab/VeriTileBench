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
  ["vto_copy_13", "vmul_26", "vlerp_13", "vmul_27", "vaddcmul_13", "vsqrt_13", "vdiv_13", "vadd_13", "vaddcdiv_13", "vto_copy_14", "vmul_28", "vlerp_14", "vmul_29", "vaddcmul_14", "vsqrt_14", "vdiv_14", "vadd_14", "vaddcdiv_14", "vto_copy_15", "vmul_30", "vlerp_15", "vmul_31", "vaddcmul_15", "vsqrt_15", "vdiv_15", "vadd_15", "vaddcdiv_15", "vto_copy_16", "vmul_32", "vlerp_16", "vmul_33", "vaddcmul_16", "vsqrt_16", "vdiv_16", "vadd_16", "vaddcdiv_16"]

private theorem source_regions :
    (interface.buffers.drop 120).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows13 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r117", "input0", "vto_copy_13", 6656⟩ rest
      gradient_bound (written_bound "vto_copy_13" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r118", "parameter0", "vmul_26", 6656⟩ rest
      parameter_bound (written_bound "vmul_26" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r119", "vto_copy_13", "vlerp_13"⟩ rest
      (written_bound "vto_copy_13" (by decide +kernel)) (written_bound "vlerp_13" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r120", "vmul_27"⟩ rest
      (written_bound "vmul_27" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r121", "vmul_27", "vto_copy_13", "vaddcmul_13"⟩ rest
      (written_bound "vmul_27" (by decide +kernel)) (written_bound "vto_copy_13" (by decide +kernel)) (written_bound "vaddcmul_13" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r122", "vaddcmul_13", "vsqrt_13"⟩ rest
      (written_bound "vaddcmul_13" (by decide +kernel)) (written_bound "vsqrt_13" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r123", "vsqrt_13", "vdiv_13"⟩ rest
      (written_bound "vsqrt_13" (by decide +kernel)) (written_bound "vdiv_13" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r124", "vdiv_13", "vadd_13"⟩ rest
      (written_bound "vdiv_13" (by decide +kernel)) (written_bound "vadd_13" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r125", "vmul_26", "vlerp_13", "vadd_13", "vaddcdiv_13"⟩ rest
      (written_bound "vmul_26" (by decide +kernel)) (written_bound "vlerp_13" (by decide +kernel)) (written_bound "vadd_13" (by decide +kernel)) (written_bound "vaddcdiv_13" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r126", "input0", "vto_copy_14", 7168⟩ rest
      gradient_bound (written_bound "vto_copy_14" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r127", "parameter0", "vmul_28", 7168⟩ rest
      parameter_bound (written_bound "vmul_28" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r128", "vto_copy_14", "vlerp_14"⟩ rest
      (written_bound "vto_copy_14" (by decide +kernel)) (written_bound "vlerp_14" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r129", "vmul_29"⟩ rest
      (written_bound "vmul_29" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r130", "vmul_29", "vto_copy_14", "vaddcmul_14"⟩ rest
      (written_bound "vmul_29" (by decide +kernel)) (written_bound "vto_copy_14" (by decide +kernel)) (written_bound "vaddcmul_14" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r131", "vaddcmul_14", "vsqrt_14"⟩ rest
      (written_bound "vaddcmul_14" (by decide +kernel)) (written_bound "vsqrt_14" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r132", "vsqrt_14", "vdiv_14"⟩ rest
      (written_bound "vsqrt_14" (by decide +kernel)) (written_bound "vdiv_14" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r133", "vdiv_14", "vadd_14"⟩ rest
      (written_bound "vdiv_14" (by decide +kernel)) (written_bound "vadd_14" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r134", "vmul_28", "vlerp_14", "vadd_14", "vaddcdiv_14"⟩ rest
      (written_bound "vmul_28" (by decide +kernel)) (written_bound "vlerp_14" (by decide +kernel)) (written_bound "vadd_14" (by decide +kernel)) (written_bound "vaddcdiv_14" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r135", "input0", "vto_copy_15", 7680⟩ rest
      gradient_bound (written_bound "vto_copy_15" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r136", "parameter0", "vmul_30", 7680⟩ rest
      parameter_bound (written_bound "vmul_30" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r137", "vto_copy_15", "vlerp_15"⟩ rest
      (written_bound "vto_copy_15" (by decide +kernel)) (written_bound "vlerp_15" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r138", "vmul_31"⟩ rest
      (written_bound "vmul_31" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r139", "vmul_31", "vto_copy_15", "vaddcmul_15"⟩ rest
      (written_bound "vmul_31" (by decide +kernel)) (written_bound "vto_copy_15" (by decide +kernel)) (written_bound "vaddcmul_15" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r140", "vaddcmul_15", "vsqrt_15"⟩ rest
      (written_bound "vaddcmul_15" (by decide +kernel)) (written_bound "vsqrt_15" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r141", "vsqrt_15", "vdiv_15"⟩ rest
      (written_bound "vsqrt_15" (by decide +kernel)) (written_bound "vdiv_15" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r142", "vdiv_15", "vadd_15"⟩ rest
      (written_bound "vdiv_15" (by decide +kernel)) (written_bound "vadd_15" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r143", "vmul_30", "vlerp_15", "vadd_15", "vaddcdiv_15"⟩ rest
      (written_bound "vmul_30" (by decide +kernel)) (written_bound "vlerp_15" (by decide +kernel)) (written_bound "vadd_15" (by decide +kernel)) (written_bound "vaddcdiv_15" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r144", "input0", "vto_copy_16", 8192⟩ rest
      gradient_bound (written_bound "vto_copy_16" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r145", "parameter0", "vmul_32", 8192⟩ rest
      parameter_bound (written_bound "vmul_32" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r146", "vto_copy_16", "vlerp_16"⟩ rest
      (written_bound "vto_copy_16" (by decide +kernel)) (written_bound "vlerp_16" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r147", "vmul_33"⟩ rest
      (written_bound "vmul_33" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r148", "vmul_33", "vto_copy_16", "vaddcmul_16"⟩ rest
      (written_bound "vmul_33" (by decide +kernel)) (written_bound "vto_copy_16" (by decide +kernel)) (written_bound "vaddcmul_16" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r149", "vaddcmul_16", "vsqrt_16"⟩ rest
      (written_bound "vaddcmul_16" (by decide +kernel)) (written_bound "vsqrt_16" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r150", "vsqrt_16", "vdiv_16"⟩ rest
      (written_bound "vsqrt_16" (by decide +kernel)) (written_bound "vdiv_16" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r151", "vdiv_16", "vadd_16"⟩ rest
      (written_bound "vdiv_16" (by decide +kernel)) (written_bound "vadd_16" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r152", "vmul_32", "vlerp_16", "vadd_16", "vaddcdiv_16"⟩ rest
      (written_bound "vmul_32" (by decide +kernel)) (written_bound "vlerp_16" (by decide +kernel)) (written_bound "vadd_16" (by decide +kernel)) (written_bound "vaddcdiv_16" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

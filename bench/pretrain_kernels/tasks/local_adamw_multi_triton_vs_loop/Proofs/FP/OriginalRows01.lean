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
  ["vto_copy_1", "vmul_2", "vlerp_1", "vmul_3", "vaddcmul_1", "vsqrt_1", "vdiv_1", "vadd_1", "vaddcdiv_1", "vto_copy_2", "vmul_4", "vlerp_2", "vmul_5", "vaddcmul_2", "vsqrt_2", "vdiv_2", "vadd_2", "vaddcdiv_2", "vto_copy_3", "vmul_6", "vlerp_3", "vmul_7", "vaddcmul_3", "vsqrt_3", "vdiv_3", "vadd_3", "vaddcdiv_3", "vto_copy_4", "vmul_8", "vlerp_4", "vmul_9", "vaddcmul_4", "vsqrt_4", "vdiv_4", "vadd_4", "vaddcdiv_4"]

private theorem source_regions :
    (interface.buffers.drop 12).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows01 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r9", "input0", "vto_copy_1", 512⟩ rest
      gradient_bound (written_bound "vto_copy_1" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r10", "parameter0", "vmul_2", 512⟩ rest
      parameter_bound (written_bound "vmul_2" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r11", "vto_copy_1", "vlerp_1"⟩ rest
      (written_bound "vto_copy_1" (by decide +kernel)) (written_bound "vlerp_1" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r12", "vmul_3"⟩ rest
      (written_bound "vmul_3" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r13", "vmul_3", "vto_copy_1", "vaddcmul_1"⟩ rest
      (written_bound "vmul_3" (by decide +kernel)) (written_bound "vto_copy_1" (by decide +kernel)) (written_bound "vaddcmul_1" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r14", "vaddcmul_1", "vsqrt_1"⟩ rest
      (written_bound "vaddcmul_1" (by decide +kernel)) (written_bound "vsqrt_1" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r15", "vsqrt_1", "vdiv_1"⟩ rest
      (written_bound "vsqrt_1" (by decide +kernel)) (written_bound "vdiv_1" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r16", "vdiv_1", "vadd_1"⟩ rest
      (written_bound "vdiv_1" (by decide +kernel)) (written_bound "vadd_1" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r17", "vmul_2", "vlerp_1", "vadd_1", "vaddcdiv_1"⟩ rest
      (written_bound "vmul_2" (by decide +kernel)) (written_bound "vlerp_1" (by decide +kernel)) (written_bound "vadd_1" (by decide +kernel)) (written_bound "vaddcdiv_1" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r18", "input0", "vto_copy_2", 1024⟩ rest
      gradient_bound (written_bound "vto_copy_2" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r19", "parameter0", "vmul_4", 1024⟩ rest
      parameter_bound (written_bound "vmul_4" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r20", "vto_copy_2", "vlerp_2"⟩ rest
      (written_bound "vto_copy_2" (by decide +kernel)) (written_bound "vlerp_2" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r21", "vmul_5"⟩ rest
      (written_bound "vmul_5" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r22", "vmul_5", "vto_copy_2", "vaddcmul_2"⟩ rest
      (written_bound "vmul_5" (by decide +kernel)) (written_bound "vto_copy_2" (by decide +kernel)) (written_bound "vaddcmul_2" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r23", "vaddcmul_2", "vsqrt_2"⟩ rest
      (written_bound "vaddcmul_2" (by decide +kernel)) (written_bound "vsqrt_2" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r24", "vsqrt_2", "vdiv_2"⟩ rest
      (written_bound "vsqrt_2" (by decide +kernel)) (written_bound "vdiv_2" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r25", "vdiv_2", "vadd_2"⟩ rest
      (written_bound "vdiv_2" (by decide +kernel)) (written_bound "vadd_2" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r26", "vmul_4", "vlerp_2", "vadd_2", "vaddcdiv_2"⟩ rest
      (written_bound "vmul_4" (by decide +kernel)) (written_bound "vlerp_2" (by decide +kernel)) (written_bound "vadd_2" (by decide +kernel)) (written_bound "vaddcdiv_2" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r27", "input0", "vto_copy_3", 1536⟩ rest
      gradient_bound (written_bound "vto_copy_3" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r28", "parameter0", "vmul_6", 1536⟩ rest
      parameter_bound (written_bound "vmul_6" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r29", "vto_copy_3", "vlerp_3"⟩ rest
      (written_bound "vto_copy_3" (by decide +kernel)) (written_bound "vlerp_3" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r30", "vmul_7"⟩ rest
      (written_bound "vmul_7" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r31", "vmul_7", "vto_copy_3", "vaddcmul_3"⟩ rest
      (written_bound "vmul_7" (by decide +kernel)) (written_bound "vto_copy_3" (by decide +kernel)) (written_bound "vaddcmul_3" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r32", "vaddcmul_3", "vsqrt_3"⟩ rest
      (written_bound "vaddcmul_3" (by decide +kernel)) (written_bound "vsqrt_3" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r33", "vsqrt_3", "vdiv_3"⟩ rest
      (written_bound "vsqrt_3" (by decide +kernel)) (written_bound "vdiv_3" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r34", "vdiv_3", "vadd_3"⟩ rest
      (written_bound "vdiv_3" (by decide +kernel)) (written_bound "vadd_3" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r35", "vmul_6", "vlerp_3", "vadd_3", "vaddcdiv_3"⟩ rest
      (written_bound "vmul_6" (by decide +kernel)) (written_bound "vlerp_3" (by decide +kernel)) (written_bound "vadd_3" (by decide +kernel)) (written_bound "vaddcdiv_3" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r36", "input0", "vto_copy_4", 2048⟩ rest
      gradient_bound (written_bound "vto_copy_4" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r37", "parameter0", "vmul_8", 2048⟩ rest
      parameter_bound (written_bound "vmul_8" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r38", "vto_copy_4", "vlerp_4"⟩ rest
      (written_bound "vto_copy_4" (by decide +kernel)) (written_bound "vlerp_4" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r39", "vmul_9"⟩ rest
      (written_bound "vmul_9" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r40", "vmul_9", "vto_copy_4", "vaddcmul_4"⟩ rest
      (written_bound "vmul_9" (by decide +kernel)) (written_bound "vto_copy_4" (by decide +kernel)) (written_bound "vaddcmul_4" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r41", "vaddcmul_4", "vsqrt_4"⟩ rest
      (written_bound "vaddcmul_4" (by decide +kernel)) (written_bound "vsqrt_4" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r42", "vsqrt_4", "vdiv_4"⟩ rest
      (written_bound "vsqrt_4" (by decide +kernel)) (written_bound "vdiv_4" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r43", "vdiv_4", "vadd_4"⟩ rest
      (written_bound "vdiv_4" (by decide +kernel)) (written_bound "vadd_4" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r44", "vmul_8", "vlerp_4", "vadd_4", "vaddcdiv_4"⟩ rest
      (written_bound "vmul_8" (by decide +kernel)) (written_bound "vlerp_4" (by decide +kernel)) (written_bound "vadd_4" (by decide +kernel)) (written_bound "vaddcdiv_4" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

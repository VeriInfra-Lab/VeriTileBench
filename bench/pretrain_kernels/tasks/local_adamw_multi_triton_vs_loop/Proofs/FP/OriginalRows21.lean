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
  ["vto_copy_21", "vmul_42", "vlerp_21", "vmul_43", "vaddcmul_21", "vsqrt_21", "vdiv_21", "vadd_21", "vaddcdiv_21", "vto_copy_22", "vmul_44", "vlerp_22", "vmul_45", "vaddcmul_22", "vsqrt_22", "vdiv_22", "vadd_22", "vaddcdiv_22", "vto_copy_23", "vmul_46", "vlerp_23", "vmul_47", "vaddcmul_23", "vsqrt_23", "vdiv_23", "vadd_23", "vaddcdiv_23", "vto_copy_24", "vmul_48", "vlerp_24", "vmul_49", "vaddcmul_24", "vsqrt_24", "vdiv_24", "vadd_24", "vaddcdiv_24"]

private theorem source_regions :
    (interface.buffers.drop 192).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows21 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r189", "input0", "vto_copy_21", 10752⟩ rest
      gradient_bound (written_bound "vto_copy_21" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r190", "parameter0", "vmul_42", 10752⟩ rest
      parameter_bound (written_bound "vmul_42" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r191", "vto_copy_21", "vlerp_21"⟩ rest
      (written_bound "vto_copy_21" (by decide +kernel)) (written_bound "vlerp_21" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r192", "vmul_43"⟩ rest
      (written_bound "vmul_43" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r193", "vmul_43", "vto_copy_21", "vaddcmul_21"⟩ rest
      (written_bound "vmul_43" (by decide +kernel)) (written_bound "vto_copy_21" (by decide +kernel)) (written_bound "vaddcmul_21" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r194", "vaddcmul_21", "vsqrt_21"⟩ rest
      (written_bound "vaddcmul_21" (by decide +kernel)) (written_bound "vsqrt_21" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r195", "vsqrt_21", "vdiv_21"⟩ rest
      (written_bound "vsqrt_21" (by decide +kernel)) (written_bound "vdiv_21" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r196", "vdiv_21", "vadd_21"⟩ rest
      (written_bound "vdiv_21" (by decide +kernel)) (written_bound "vadd_21" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r197", "vmul_42", "vlerp_21", "vadd_21", "vaddcdiv_21"⟩ rest
      (written_bound "vmul_42" (by decide +kernel)) (written_bound "vlerp_21" (by decide +kernel)) (written_bound "vadd_21" (by decide +kernel)) (written_bound "vaddcdiv_21" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r198", "input0", "vto_copy_22", 11264⟩ rest
      gradient_bound (written_bound "vto_copy_22" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r199", "parameter0", "vmul_44", 11264⟩ rest
      parameter_bound (written_bound "vmul_44" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r200", "vto_copy_22", "vlerp_22"⟩ rest
      (written_bound "vto_copy_22" (by decide +kernel)) (written_bound "vlerp_22" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r201", "vmul_45"⟩ rest
      (written_bound "vmul_45" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r202", "vmul_45", "vto_copy_22", "vaddcmul_22"⟩ rest
      (written_bound "vmul_45" (by decide +kernel)) (written_bound "vto_copy_22" (by decide +kernel)) (written_bound "vaddcmul_22" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r203", "vaddcmul_22", "vsqrt_22"⟩ rest
      (written_bound "vaddcmul_22" (by decide +kernel)) (written_bound "vsqrt_22" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r204", "vsqrt_22", "vdiv_22"⟩ rest
      (written_bound "vsqrt_22" (by decide +kernel)) (written_bound "vdiv_22" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r205", "vdiv_22", "vadd_22"⟩ rest
      (written_bound "vdiv_22" (by decide +kernel)) (written_bound "vadd_22" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r206", "vmul_44", "vlerp_22", "vadd_22", "vaddcdiv_22"⟩ rest
      (written_bound "vmul_44" (by decide +kernel)) (written_bound "vlerp_22" (by decide +kernel)) (written_bound "vadd_22" (by decide +kernel)) (written_bound "vaddcdiv_22" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r207", "input0", "vto_copy_23", 11776⟩ rest
      gradient_bound (written_bound "vto_copy_23" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r208", "parameter0", "vmul_46", 11776⟩ rest
      parameter_bound (written_bound "vmul_46" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r209", "vto_copy_23", "vlerp_23"⟩ rest
      (written_bound "vto_copy_23" (by decide +kernel)) (written_bound "vlerp_23" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r210", "vmul_47"⟩ rest
      (written_bound "vmul_47" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r211", "vmul_47", "vto_copy_23", "vaddcmul_23"⟩ rest
      (written_bound "vmul_47" (by decide +kernel)) (written_bound "vto_copy_23" (by decide +kernel)) (written_bound "vaddcmul_23" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r212", "vaddcmul_23", "vsqrt_23"⟩ rest
      (written_bound "vaddcmul_23" (by decide +kernel)) (written_bound "vsqrt_23" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r213", "vsqrt_23", "vdiv_23"⟩ rest
      (written_bound "vsqrt_23" (by decide +kernel)) (written_bound "vdiv_23" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r214", "vdiv_23", "vadd_23"⟩ rest
      (written_bound "vdiv_23" (by decide +kernel)) (written_bound "vadd_23" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r215", "vmul_46", "vlerp_23", "vadd_23", "vaddcdiv_23"⟩ rest
      (written_bound "vmul_46" (by decide +kernel)) (written_bound "vlerp_23" (by decide +kernel)) (written_bound "vadd_23" (by decide +kernel)) (written_bound "vaddcdiv_23" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r216", "input0", "vto_copy_24", 12288⟩ rest
      gradient_bound (written_bound "vto_copy_24" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r217", "parameter0", "vmul_48", 12288⟩ rest
      parameter_bound (written_bound "vmul_48" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r218", "vto_copy_24", "vlerp_24"⟩ rest
      (written_bound "vto_copy_24" (by decide +kernel)) (written_bound "vlerp_24" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r219", "vmul_49"⟩ rest
      (written_bound "vmul_49" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r220", "vmul_49", "vto_copy_24", "vaddcmul_24"⟩ rest
      (written_bound "vmul_49" (by decide +kernel)) (written_bound "vto_copy_24" (by decide +kernel)) (written_bound "vaddcmul_24" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r221", "vaddcmul_24", "vsqrt_24"⟩ rest
      (written_bound "vaddcmul_24" (by decide +kernel)) (written_bound "vsqrt_24" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r222", "vsqrt_24", "vdiv_24"⟩ rest
      (written_bound "vsqrt_24" (by decide +kernel)) (written_bound "vdiv_24" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r223", "vdiv_24", "vadd_24"⟩ rest
      (written_bound "vdiv_24" (by decide +kernel)) (written_bound "vadd_24" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r224", "vmul_48", "vlerp_24", "vadd_24", "vaddcdiv_24"⟩ rest
      (written_bound "vmul_48" (by decide +kernel)) (written_bound "vlerp_24" (by decide +kernel)) (written_bound "vadd_24" (by decide +kernel)) (written_bound "vaddcdiv_24" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

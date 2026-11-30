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
  ["vto_copy_25", "vmul_50", "vlerp_25", "vmul_51", "vaddcmul_25", "vsqrt_25", "vdiv_25", "vadd_25", "vaddcdiv_25", "vto_copy_26", "vmul_52", "vlerp_26", "vmul_53", "vaddcmul_26", "vsqrt_26", "vdiv_26", "vadd_26", "vaddcdiv_26", "vto_copy_27", "vmul_54", "vlerp_27", "vmul_55", "vaddcmul_27", "vsqrt_27", "vdiv_27", "vadd_27", "vaddcdiv_27", "vto_copy_28", "vmul_56", "vlerp_28", "vmul_57", "vaddcmul_28", "vsqrt_28", "vdiv_28", "vadd_28", "vaddcdiv_28"]

private theorem source_regions :
    (interface.buffers.drop 228).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows25 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r225", "input0", "vto_copy_25", 12800⟩ rest
      gradient_bound (written_bound "vto_copy_25" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r226", "parameter0", "vmul_50", 12800⟩ rest
      parameter_bound (written_bound "vmul_50" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r227", "vto_copy_25", "vlerp_25"⟩ rest
      (written_bound "vto_copy_25" (by decide +kernel)) (written_bound "vlerp_25" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r228", "vmul_51"⟩ rest
      (written_bound "vmul_51" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r229", "vmul_51", "vto_copy_25", "vaddcmul_25"⟩ rest
      (written_bound "vmul_51" (by decide +kernel)) (written_bound "vto_copy_25" (by decide +kernel)) (written_bound "vaddcmul_25" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r230", "vaddcmul_25", "vsqrt_25"⟩ rest
      (written_bound "vaddcmul_25" (by decide +kernel)) (written_bound "vsqrt_25" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r231", "vsqrt_25", "vdiv_25"⟩ rest
      (written_bound "vsqrt_25" (by decide +kernel)) (written_bound "vdiv_25" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r232", "vdiv_25", "vadd_25"⟩ rest
      (written_bound "vdiv_25" (by decide +kernel)) (written_bound "vadd_25" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r233", "vmul_50", "vlerp_25", "vadd_25", "vaddcdiv_25"⟩ rest
      (written_bound "vmul_50" (by decide +kernel)) (written_bound "vlerp_25" (by decide +kernel)) (written_bound "vadd_25" (by decide +kernel)) (written_bound "vaddcdiv_25" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r234", "input0", "vto_copy_26", 13312⟩ rest
      gradient_bound (written_bound "vto_copy_26" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r235", "parameter0", "vmul_52", 13312⟩ rest
      parameter_bound (written_bound "vmul_52" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r236", "vto_copy_26", "vlerp_26"⟩ rest
      (written_bound "vto_copy_26" (by decide +kernel)) (written_bound "vlerp_26" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r237", "vmul_53"⟩ rest
      (written_bound "vmul_53" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r238", "vmul_53", "vto_copy_26", "vaddcmul_26"⟩ rest
      (written_bound "vmul_53" (by decide +kernel)) (written_bound "vto_copy_26" (by decide +kernel)) (written_bound "vaddcmul_26" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r239", "vaddcmul_26", "vsqrt_26"⟩ rest
      (written_bound "vaddcmul_26" (by decide +kernel)) (written_bound "vsqrt_26" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r240", "vsqrt_26", "vdiv_26"⟩ rest
      (written_bound "vsqrt_26" (by decide +kernel)) (written_bound "vdiv_26" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r241", "vdiv_26", "vadd_26"⟩ rest
      (written_bound "vdiv_26" (by decide +kernel)) (written_bound "vadd_26" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r242", "vmul_52", "vlerp_26", "vadd_26", "vaddcdiv_26"⟩ rest
      (written_bound "vmul_52" (by decide +kernel)) (written_bound "vlerp_26" (by decide +kernel)) (written_bound "vadd_26" (by decide +kernel)) (written_bound "vaddcdiv_26" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r243", "input0", "vto_copy_27", 13824⟩ rest
      gradient_bound (written_bound "vto_copy_27" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r244", "parameter0", "vmul_54", 13824⟩ rest
      parameter_bound (written_bound "vmul_54" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r245", "vto_copy_27", "vlerp_27"⟩ rest
      (written_bound "vto_copy_27" (by decide +kernel)) (written_bound "vlerp_27" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r246", "vmul_55"⟩ rest
      (written_bound "vmul_55" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r247", "vmul_55", "vto_copy_27", "vaddcmul_27"⟩ rest
      (written_bound "vmul_55" (by decide +kernel)) (written_bound "vto_copy_27" (by decide +kernel)) (written_bound "vaddcmul_27" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r248", "vaddcmul_27", "vsqrt_27"⟩ rest
      (written_bound "vaddcmul_27" (by decide +kernel)) (written_bound "vsqrt_27" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r249", "vsqrt_27", "vdiv_27"⟩ rest
      (written_bound "vsqrt_27" (by decide +kernel)) (written_bound "vdiv_27" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r250", "vdiv_27", "vadd_27"⟩ rest
      (written_bound "vdiv_27" (by decide +kernel)) (written_bound "vadd_27" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r251", "vmul_54", "vlerp_27", "vadd_27", "vaddcdiv_27"⟩ rest
      (written_bound "vmul_54" (by decide +kernel)) (written_bound "vlerp_27" (by decide +kernel)) (written_bound "vadd_27" (by decide +kernel)) (written_bound "vaddcdiv_27" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r252", "input0", "vto_copy_28", 14336⟩ rest
      gradient_bound (written_bound "vto_copy_28" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r253", "parameter0", "vmul_56", 14336⟩ rest
      parameter_bound (written_bound "vmul_56" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r254", "vto_copy_28", "vlerp_28"⟩ rest
      (written_bound "vto_copy_28" (by decide +kernel)) (written_bound "vlerp_28" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r255", "vmul_57"⟩ rest
      (written_bound "vmul_57" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r256", "vmul_57", "vto_copy_28", "vaddcmul_28"⟩ rest
      (written_bound "vmul_57" (by decide +kernel)) (written_bound "vto_copy_28" (by decide +kernel)) (written_bound "vaddcmul_28" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r257", "vaddcmul_28", "vsqrt_28"⟩ rest
      (written_bound "vaddcmul_28" (by decide +kernel)) (written_bound "vsqrt_28" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r258", "vsqrt_28", "vdiv_28"⟩ rest
      (written_bound "vsqrt_28" (by decide +kernel)) (written_bound "vdiv_28" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r259", "vdiv_28", "vadd_28"⟩ rest
      (written_bound "vdiv_28" (by decide +kernel)) (written_bound "vadd_28" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r260", "vmul_56", "vlerp_28", "vadd_28", "vaddcdiv_28"⟩ rest
      (written_bound "vmul_56" (by decide +kernel)) (written_bound "vlerp_28" (by decide +kernel)) (written_bound "vadd_28" (by decide +kernel)) (written_bound "vaddcdiv_28" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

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
  ["vto_copy_29", "vmul_58", "vlerp_29", "vmul_59", "vaddcmul_29", "vsqrt_29", "vdiv_29", "vadd_29", "vaddcdiv_29", "vto_copy_30", "vmul_60", "vlerp_30", "vmul_61", "vaddcmul_30", "vsqrt_30", "vdiv_30", "vadd_30", "vaddcdiv_30", "vto_copy_31", "vmul_62", "vlerp_31", "vmul_63", "vaddcmul_31", "vsqrt_31", "vdiv_31", "vadd_31", "vaddcdiv_31"]

private theorem source_regions :
    (interface.buffers.drop 264).take 27 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def originalRows29 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    OriginalRowStep0.plan ⟨"r261", "input0", "vto_copy_29", 14848⟩ rest
      gradient_bound (written_bound "vto_copy_29" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r262", "parameter0", "vmul_58", 14848⟩ rest
      parameter_bound (written_bound "vmul_58" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r263", "vto_copy_29", "vlerp_29"⟩ rest
      (written_bound "vto_copy_29" (by decide +kernel)) (written_bound "vlerp_29" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r264", "vmul_59"⟩ rest
      (written_bound "vmul_59" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r265", "vmul_59", "vto_copy_29", "vaddcmul_29"⟩ rest
      (written_bound "vmul_59" (by decide +kernel)) (written_bound "vto_copy_29" (by decide +kernel)) (written_bound "vaddcmul_29" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r266", "vaddcmul_29", "vsqrt_29"⟩ rest
      (written_bound "vaddcmul_29" (by decide +kernel)) (written_bound "vsqrt_29" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r267", "vsqrt_29", "vdiv_29"⟩ rest
      (written_bound "vsqrt_29" (by decide +kernel)) (written_bound "vdiv_29" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r268", "vdiv_29", "vadd_29"⟩ rest
      (written_bound "vdiv_29" (by decide +kernel)) (written_bound "vadd_29" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r269", "vmul_58", "vlerp_29", "vadd_29", "vaddcdiv_29"⟩ rest
      (written_bound "vmul_58" (by decide +kernel)) (written_bound "vlerp_29" (by decide +kernel)) (written_bound "vadd_29" (by decide +kernel)) (written_bound "vaddcdiv_29" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r270", "input0", "vto_copy_30", 15360⟩ rest
      gradient_bound (written_bound "vto_copy_30" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r271", "parameter0", "vmul_60", 15360⟩ rest
      parameter_bound (written_bound "vmul_60" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r272", "vto_copy_30", "vlerp_30"⟩ rest
      (written_bound "vto_copy_30" (by decide +kernel)) (written_bound "vlerp_30" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r273", "vmul_61"⟩ rest
      (written_bound "vmul_61" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r274", "vmul_61", "vto_copy_30", "vaddcmul_30"⟩ rest
      (written_bound "vmul_61" (by decide +kernel)) (written_bound "vto_copy_30" (by decide +kernel)) (written_bound "vaddcmul_30" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r275", "vaddcmul_30", "vsqrt_30"⟩ rest
      (written_bound "vaddcmul_30" (by decide +kernel)) (written_bound "vsqrt_30" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r276", "vsqrt_30", "vdiv_30"⟩ rest
      (written_bound "vsqrt_30" (by decide +kernel)) (written_bound "vdiv_30" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r277", "vdiv_30", "vadd_30"⟩ rest
      (written_bound "vdiv_30" (by decide +kernel)) (written_bound "vadd_30" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r278", "vmul_60", "vlerp_30", "vadd_30", "vaddcdiv_30"⟩ rest
      (written_bound "vmul_60" (by decide +kernel)) (written_bound "vlerp_30" (by decide +kernel)) (written_bound "vadd_30" (by decide +kernel)) (written_bound "vaddcdiv_30" (by decide +kernel)),
    OriginalRowStep0.plan ⟨"r279", "input0", "vto_copy_31", 15872⟩ rest
      gradient_bound (written_bound "vto_copy_31" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep1.plan ⟨"r280", "parameter0", "vmul_62", 15872⟩ rest
      parameter_bound (written_bound "vmul_62" (by decide +kernel)) (by decide +kernel),
    OriginalRowStep2.plan ⟨"r281", "vto_copy_31", "vlerp_31"⟩ rest
      (written_bound "vto_copy_31" (by decide +kernel)) (written_bound "vlerp_31" (by decide +kernel)),
    OriginalRowStep3.plan ⟨"r282", "vmul_63"⟩ rest
      (written_bound "vmul_63" (by decide +kernel)),
    OriginalRowStep4.plan ⟨"r283", "vmul_63", "vto_copy_31", "vaddcmul_31"⟩ rest
      (written_bound "vmul_63" (by decide +kernel)) (written_bound "vto_copy_31" (by decide +kernel)) (written_bound "vaddcmul_31" (by decide +kernel)),
    OriginalRowStep5.plan ⟨"r284", "vaddcmul_31", "vsqrt_31"⟩ rest
      (written_bound "vaddcmul_31" (by decide +kernel)) (written_bound "vsqrt_31" (by decide +kernel)),
    OriginalRowStep6.plan ⟨"r285", "vsqrt_31", "vdiv_31"⟩ rest
      (written_bound "vsqrt_31" (by decide +kernel)) (written_bound "vdiv_31" (by decide +kernel)),
    OriginalRowStep7.plan ⟨"r286", "vdiv_31", "vadd_31"⟩ rest
      (written_bound "vdiv_31" (by decide +kernel)) (written_bound "vadd_31" (by decide +kernel)),
    OriginalRowStep8.plan ⟨"r287", "vmul_62", "vlerp_31", "vadd_31", "vaddcdiv_31"⟩ rest
      (written_bound "vmul_62" (by decide +kernel)) (written_bound "vlerp_31" (by decide +kernel)) (written_bound "vadd_31" (by decide +kernel)) (written_bound "vaddcdiv_31" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

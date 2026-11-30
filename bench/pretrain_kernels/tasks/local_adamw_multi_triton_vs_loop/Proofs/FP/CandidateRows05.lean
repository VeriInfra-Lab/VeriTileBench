import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep0
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep1
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep2
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep3
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep4
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep5
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep6
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep7
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep8
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep9
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep10
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRowStep11

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000

private def writtenRegions : List RegionName :=
  ["candidate_vto_copy_5", "candidate_vfma_35", "candidate_vsub_5", "candidate_vfma_36", "candidate_vfma_37", "candidate_vfma_38", "candidate_vfma_39", "candidate_vsqrt_5", "candidate_vfma_40", "candidate_vadd_5", "candidate_vdiv_5", "candidate_vfma_41", "candidate_vto_copy_6", "candidate_vfma_42", "candidate_vsub_6", "candidate_vfma_43", "candidate_vfma_44", "candidate_vfma_45", "candidate_vfma_46", "candidate_vsqrt_6", "candidate_vfma_47", "candidate_vadd_6", "candidate_vdiv_6", "candidate_vfma_48", "candidate_vto_copy_7", "candidate_vfma_49", "candidate_vsub_7", "candidate_vfma_50", "candidate_vfma_51", "candidate_vfma_52", "candidate_vfma_53", "candidate_vsqrt_7", "candidate_vfma_54", "candidate_vadd_7", "candidate_vdiv_7", "candidate_vfma_55", "candidate_vto_copy_8", "candidate_vfma_56", "candidate_vsub_8", "candidate_vfma_57", "candidate_vfma_58", "candidate_vfma_59", "candidate_vfma_60", "candidate_vsqrt_8", "candidate_vfma_61", "candidate_vadd_8", "candidate_vdiv_8", "candidate_vfma_62"]

private theorem source_regions :
    (interface.buffers.drop 352).take 48 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows05 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r60", "input0", "candidate_vto_copy_5", 2560⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_5" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r61", "parameter0", "candidate_vfma_35", 2560⟩ rest
      parameter_bound (written_bound "candidate_vfma_35" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r62", "candidate_vto_copy_5", "candidate_vsub_5"⟩ rest
      (written_bound "candidate_vto_copy_5" (by decide +kernel)) (written_bound "candidate_vsub_5" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r63", "candidate_vsub_5", "candidate_vfma_36"⟩ rest
      (written_bound "candidate_vsub_5" (by decide +kernel)) (written_bound "candidate_vfma_36" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r64", "candidate_vto_copy_5", "candidate_vfma_37"⟩ rest
      (written_bound "candidate_vto_copy_5" (by decide +kernel)) (written_bound "candidate_vfma_37" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r65", "candidate_vfma_38"⟩ rest
      (written_bound "candidate_vfma_38" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r66", "candidate_vfma_37", "candidate_vfma_38", "candidate_vfma_39"⟩ rest
      (written_bound "candidate_vfma_37" (by decide +kernel)) (written_bound "candidate_vfma_38" (by decide +kernel)) (written_bound "candidate_vfma_39" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r67", "candidate_vfma_39", "candidate_vsqrt_5"⟩ rest
      (written_bound "candidate_vfma_39" (by decide +kernel)) (written_bound "candidate_vsqrt_5" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r68", "candidate_vsqrt_5", "candidate_vfma_40"⟩ rest
      (written_bound "candidate_vsqrt_5" (by decide +kernel)) (written_bound "candidate_vfma_40" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r69", "candidate_vfma_40", "candidate_vadd_5"⟩ rest
      (written_bound "candidate_vfma_40" (by decide +kernel)) (written_bound "candidate_vadd_5" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r70", "candidate_vfma_36", "candidate_vadd_5", "candidate_vdiv_5"⟩ rest
      (written_bound "candidate_vfma_36" (by decide +kernel)) (written_bound "candidate_vadd_5" (by decide +kernel)) (written_bound "candidate_vdiv_5" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r71", "candidate_vdiv_5", "candidate_vfma_35", "candidate_vfma_41"⟩ rest
      (written_bound "candidate_vdiv_5" (by decide +kernel)) (written_bound "candidate_vfma_35" (by decide +kernel)) (written_bound "candidate_vfma_41" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r72", "input0", "candidate_vto_copy_6", 3072⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_6" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r73", "parameter0", "candidate_vfma_42", 3072⟩ rest
      parameter_bound (written_bound "candidate_vfma_42" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r74", "candidate_vto_copy_6", "candidate_vsub_6"⟩ rest
      (written_bound "candidate_vto_copy_6" (by decide +kernel)) (written_bound "candidate_vsub_6" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r75", "candidate_vsub_6", "candidate_vfma_43"⟩ rest
      (written_bound "candidate_vsub_6" (by decide +kernel)) (written_bound "candidate_vfma_43" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r76", "candidate_vto_copy_6", "candidate_vfma_44"⟩ rest
      (written_bound "candidate_vto_copy_6" (by decide +kernel)) (written_bound "candidate_vfma_44" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r77", "candidate_vfma_45"⟩ rest
      (written_bound "candidate_vfma_45" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r78", "candidate_vfma_44", "candidate_vfma_45", "candidate_vfma_46"⟩ rest
      (written_bound "candidate_vfma_44" (by decide +kernel)) (written_bound "candidate_vfma_45" (by decide +kernel)) (written_bound "candidate_vfma_46" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r79", "candidate_vfma_46", "candidate_vsqrt_6"⟩ rest
      (written_bound "candidate_vfma_46" (by decide +kernel)) (written_bound "candidate_vsqrt_6" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r80", "candidate_vsqrt_6", "candidate_vfma_47"⟩ rest
      (written_bound "candidate_vsqrt_6" (by decide +kernel)) (written_bound "candidate_vfma_47" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r81", "candidate_vfma_47", "candidate_vadd_6"⟩ rest
      (written_bound "candidate_vfma_47" (by decide +kernel)) (written_bound "candidate_vadd_6" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r82", "candidate_vfma_43", "candidate_vadd_6", "candidate_vdiv_6"⟩ rest
      (written_bound "candidate_vfma_43" (by decide +kernel)) (written_bound "candidate_vadd_6" (by decide +kernel)) (written_bound "candidate_vdiv_6" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r83", "candidate_vdiv_6", "candidate_vfma_42", "candidate_vfma_48"⟩ rest
      (written_bound "candidate_vdiv_6" (by decide +kernel)) (written_bound "candidate_vfma_42" (by decide +kernel)) (written_bound "candidate_vfma_48" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r84", "input0", "candidate_vto_copy_7", 3584⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_7" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r85", "parameter0", "candidate_vfma_49", 3584⟩ rest
      parameter_bound (written_bound "candidate_vfma_49" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r86", "candidate_vto_copy_7", "candidate_vsub_7"⟩ rest
      (written_bound "candidate_vto_copy_7" (by decide +kernel)) (written_bound "candidate_vsub_7" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r87", "candidate_vsub_7", "candidate_vfma_50"⟩ rest
      (written_bound "candidate_vsub_7" (by decide +kernel)) (written_bound "candidate_vfma_50" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r88", "candidate_vto_copy_7", "candidate_vfma_51"⟩ rest
      (written_bound "candidate_vto_copy_7" (by decide +kernel)) (written_bound "candidate_vfma_51" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r89", "candidate_vfma_52"⟩ rest
      (written_bound "candidate_vfma_52" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r90", "candidate_vfma_51", "candidate_vfma_52", "candidate_vfma_53"⟩ rest
      (written_bound "candidate_vfma_51" (by decide +kernel)) (written_bound "candidate_vfma_52" (by decide +kernel)) (written_bound "candidate_vfma_53" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r91", "candidate_vfma_53", "candidate_vsqrt_7"⟩ rest
      (written_bound "candidate_vfma_53" (by decide +kernel)) (written_bound "candidate_vsqrt_7" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r92", "candidate_vsqrt_7", "candidate_vfma_54"⟩ rest
      (written_bound "candidate_vsqrt_7" (by decide +kernel)) (written_bound "candidate_vfma_54" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r93", "candidate_vfma_54", "candidate_vadd_7"⟩ rest
      (written_bound "candidate_vfma_54" (by decide +kernel)) (written_bound "candidate_vadd_7" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r94", "candidate_vfma_50", "candidate_vadd_7", "candidate_vdiv_7"⟩ rest
      (written_bound "candidate_vfma_50" (by decide +kernel)) (written_bound "candidate_vadd_7" (by decide +kernel)) (written_bound "candidate_vdiv_7" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r95", "candidate_vdiv_7", "candidate_vfma_49", "candidate_vfma_55"⟩ rest
      (written_bound "candidate_vdiv_7" (by decide +kernel)) (written_bound "candidate_vfma_49" (by decide +kernel)) (written_bound "candidate_vfma_55" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r96", "input0", "candidate_vto_copy_8", 4096⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_8" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r97", "parameter0", "candidate_vfma_56", 4096⟩ rest
      parameter_bound (written_bound "candidate_vfma_56" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r98", "candidate_vto_copy_8", "candidate_vsub_8"⟩ rest
      (written_bound "candidate_vto_copy_8" (by decide +kernel)) (written_bound "candidate_vsub_8" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r99", "candidate_vsub_8", "candidate_vfma_57"⟩ rest
      (written_bound "candidate_vsub_8" (by decide +kernel)) (written_bound "candidate_vfma_57" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r100", "candidate_vto_copy_8", "candidate_vfma_58"⟩ rest
      (written_bound "candidate_vto_copy_8" (by decide +kernel)) (written_bound "candidate_vfma_58" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r101", "candidate_vfma_59"⟩ rest
      (written_bound "candidate_vfma_59" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r102", "candidate_vfma_58", "candidate_vfma_59", "candidate_vfma_60"⟩ rest
      (written_bound "candidate_vfma_58" (by decide +kernel)) (written_bound "candidate_vfma_59" (by decide +kernel)) (written_bound "candidate_vfma_60" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r103", "candidate_vfma_60", "candidate_vsqrt_8"⟩ rest
      (written_bound "candidate_vfma_60" (by decide +kernel)) (written_bound "candidate_vsqrt_8" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r104", "candidate_vsqrt_8", "candidate_vfma_61"⟩ rest
      (written_bound "candidate_vsqrt_8" (by decide +kernel)) (written_bound "candidate_vfma_61" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r105", "candidate_vfma_61", "candidate_vadd_8"⟩ rest
      (written_bound "candidate_vfma_61" (by decide +kernel)) (written_bound "candidate_vadd_8" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r106", "candidate_vfma_57", "candidate_vadd_8", "candidate_vdiv_8"⟩ rest
      (written_bound "candidate_vfma_57" (by decide +kernel)) (written_bound "candidate_vadd_8" (by decide +kernel)) (written_bound "candidate_vdiv_8" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r107", "candidate_vdiv_8", "candidate_vfma_56", "candidate_vfma_62"⟩ rest
      (written_bound "candidate_vdiv_8" (by decide +kernel)) (written_bound "candidate_vfma_56" (by decide +kernel)) (written_bound "candidate_vfma_62" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

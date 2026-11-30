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
  ["candidate_vto_copy_9", "candidate_vfma_63", "candidate_vsub_9", "candidate_vfma_64", "candidate_vfma_65", "candidate_vfma_66", "candidate_vfma_67", "candidate_vsqrt_9", "candidate_vfma_68", "candidate_vadd_9", "candidate_vdiv_9", "candidate_vfma_69", "candidate_vto_copy_10", "candidate_vfma_70", "candidate_vsub_10", "candidate_vfma_71", "candidate_vfma_72", "candidate_vfma_73", "candidate_vfma_74", "candidate_vsqrt_10", "candidate_vfma_75", "candidate_vadd_10", "candidate_vdiv_10", "candidate_vfma_76", "candidate_vto_copy_11", "candidate_vfma_77", "candidate_vsub_11", "candidate_vfma_78", "candidate_vfma_79", "candidate_vfma_80", "candidate_vfma_81", "candidate_vsqrt_11", "candidate_vfma_82", "candidate_vadd_11", "candidate_vdiv_11", "candidate_vfma_83", "candidate_vto_copy_12", "candidate_vfma_84", "candidate_vsub_12", "candidate_vfma_85", "candidate_vfma_86", "candidate_vfma_87", "candidate_vfma_88", "candidate_vsqrt_12", "candidate_vfma_89", "candidate_vadd_12", "candidate_vdiv_12", "candidate_vfma_90"]

private theorem source_regions :
    (interface.buffers.drop 400).take 48 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows09 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r108", "input0", "candidate_vto_copy_9", 4608⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_9" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r109", "parameter0", "candidate_vfma_63", 4608⟩ rest
      parameter_bound (written_bound "candidate_vfma_63" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r110", "candidate_vto_copy_9", "candidate_vsub_9"⟩ rest
      (written_bound "candidate_vto_copy_9" (by decide +kernel)) (written_bound "candidate_vsub_9" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r111", "candidate_vsub_9", "candidate_vfma_64"⟩ rest
      (written_bound "candidate_vsub_9" (by decide +kernel)) (written_bound "candidate_vfma_64" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r112", "candidate_vto_copy_9", "candidate_vfma_65"⟩ rest
      (written_bound "candidate_vto_copy_9" (by decide +kernel)) (written_bound "candidate_vfma_65" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r113", "candidate_vfma_66"⟩ rest
      (written_bound "candidate_vfma_66" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r114", "candidate_vfma_65", "candidate_vfma_66", "candidate_vfma_67"⟩ rest
      (written_bound "candidate_vfma_65" (by decide +kernel)) (written_bound "candidate_vfma_66" (by decide +kernel)) (written_bound "candidate_vfma_67" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r115", "candidate_vfma_67", "candidate_vsqrt_9"⟩ rest
      (written_bound "candidate_vfma_67" (by decide +kernel)) (written_bound "candidate_vsqrt_9" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r116", "candidate_vsqrt_9", "candidate_vfma_68"⟩ rest
      (written_bound "candidate_vsqrt_9" (by decide +kernel)) (written_bound "candidate_vfma_68" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r117", "candidate_vfma_68", "candidate_vadd_9"⟩ rest
      (written_bound "candidate_vfma_68" (by decide +kernel)) (written_bound "candidate_vadd_9" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r118", "candidate_vfma_64", "candidate_vadd_9", "candidate_vdiv_9"⟩ rest
      (written_bound "candidate_vfma_64" (by decide +kernel)) (written_bound "candidate_vadd_9" (by decide +kernel)) (written_bound "candidate_vdiv_9" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r119", "candidate_vdiv_9", "candidate_vfma_63", "candidate_vfma_69"⟩ rest
      (written_bound "candidate_vdiv_9" (by decide +kernel)) (written_bound "candidate_vfma_63" (by decide +kernel)) (written_bound "candidate_vfma_69" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r120", "input0", "candidate_vto_copy_10", 5120⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_10" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r121", "parameter0", "candidate_vfma_70", 5120⟩ rest
      parameter_bound (written_bound "candidate_vfma_70" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r122", "candidate_vto_copy_10", "candidate_vsub_10"⟩ rest
      (written_bound "candidate_vto_copy_10" (by decide +kernel)) (written_bound "candidate_vsub_10" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r123", "candidate_vsub_10", "candidate_vfma_71"⟩ rest
      (written_bound "candidate_vsub_10" (by decide +kernel)) (written_bound "candidate_vfma_71" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r124", "candidate_vto_copy_10", "candidate_vfma_72"⟩ rest
      (written_bound "candidate_vto_copy_10" (by decide +kernel)) (written_bound "candidate_vfma_72" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r125", "candidate_vfma_73"⟩ rest
      (written_bound "candidate_vfma_73" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r126", "candidate_vfma_72", "candidate_vfma_73", "candidate_vfma_74"⟩ rest
      (written_bound "candidate_vfma_72" (by decide +kernel)) (written_bound "candidate_vfma_73" (by decide +kernel)) (written_bound "candidate_vfma_74" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r127", "candidate_vfma_74", "candidate_vsqrt_10"⟩ rest
      (written_bound "candidate_vfma_74" (by decide +kernel)) (written_bound "candidate_vsqrt_10" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r128", "candidate_vsqrt_10", "candidate_vfma_75"⟩ rest
      (written_bound "candidate_vsqrt_10" (by decide +kernel)) (written_bound "candidate_vfma_75" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r129", "candidate_vfma_75", "candidate_vadd_10"⟩ rest
      (written_bound "candidate_vfma_75" (by decide +kernel)) (written_bound "candidate_vadd_10" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r130", "candidate_vfma_71", "candidate_vadd_10", "candidate_vdiv_10"⟩ rest
      (written_bound "candidate_vfma_71" (by decide +kernel)) (written_bound "candidate_vadd_10" (by decide +kernel)) (written_bound "candidate_vdiv_10" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r131", "candidate_vdiv_10", "candidate_vfma_70", "candidate_vfma_76"⟩ rest
      (written_bound "candidate_vdiv_10" (by decide +kernel)) (written_bound "candidate_vfma_70" (by decide +kernel)) (written_bound "candidate_vfma_76" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r132", "input0", "candidate_vto_copy_11", 5632⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_11" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r133", "parameter0", "candidate_vfma_77", 5632⟩ rest
      parameter_bound (written_bound "candidate_vfma_77" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r134", "candidate_vto_copy_11", "candidate_vsub_11"⟩ rest
      (written_bound "candidate_vto_copy_11" (by decide +kernel)) (written_bound "candidate_vsub_11" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r135", "candidate_vsub_11", "candidate_vfma_78"⟩ rest
      (written_bound "candidate_vsub_11" (by decide +kernel)) (written_bound "candidate_vfma_78" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r136", "candidate_vto_copy_11", "candidate_vfma_79"⟩ rest
      (written_bound "candidate_vto_copy_11" (by decide +kernel)) (written_bound "candidate_vfma_79" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r137", "candidate_vfma_80"⟩ rest
      (written_bound "candidate_vfma_80" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r138", "candidate_vfma_79", "candidate_vfma_80", "candidate_vfma_81"⟩ rest
      (written_bound "candidate_vfma_79" (by decide +kernel)) (written_bound "candidate_vfma_80" (by decide +kernel)) (written_bound "candidate_vfma_81" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r139", "candidate_vfma_81", "candidate_vsqrt_11"⟩ rest
      (written_bound "candidate_vfma_81" (by decide +kernel)) (written_bound "candidate_vsqrt_11" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r140", "candidate_vsqrt_11", "candidate_vfma_82"⟩ rest
      (written_bound "candidate_vsqrt_11" (by decide +kernel)) (written_bound "candidate_vfma_82" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r141", "candidate_vfma_82", "candidate_vadd_11"⟩ rest
      (written_bound "candidate_vfma_82" (by decide +kernel)) (written_bound "candidate_vadd_11" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r142", "candidate_vfma_78", "candidate_vadd_11", "candidate_vdiv_11"⟩ rest
      (written_bound "candidate_vfma_78" (by decide +kernel)) (written_bound "candidate_vadd_11" (by decide +kernel)) (written_bound "candidate_vdiv_11" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r143", "candidate_vdiv_11", "candidate_vfma_77", "candidate_vfma_83"⟩ rest
      (written_bound "candidate_vdiv_11" (by decide +kernel)) (written_bound "candidate_vfma_77" (by decide +kernel)) (written_bound "candidate_vfma_83" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r144", "input0", "candidate_vto_copy_12", 6144⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_12" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r145", "parameter0", "candidate_vfma_84", 6144⟩ rest
      parameter_bound (written_bound "candidate_vfma_84" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r146", "candidate_vto_copy_12", "candidate_vsub_12"⟩ rest
      (written_bound "candidate_vto_copy_12" (by decide +kernel)) (written_bound "candidate_vsub_12" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r147", "candidate_vsub_12", "candidate_vfma_85"⟩ rest
      (written_bound "candidate_vsub_12" (by decide +kernel)) (written_bound "candidate_vfma_85" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r148", "candidate_vto_copy_12", "candidate_vfma_86"⟩ rest
      (written_bound "candidate_vto_copy_12" (by decide +kernel)) (written_bound "candidate_vfma_86" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r149", "candidate_vfma_87"⟩ rest
      (written_bound "candidate_vfma_87" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r150", "candidate_vfma_86", "candidate_vfma_87", "candidate_vfma_88"⟩ rest
      (written_bound "candidate_vfma_86" (by decide +kernel)) (written_bound "candidate_vfma_87" (by decide +kernel)) (written_bound "candidate_vfma_88" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r151", "candidate_vfma_88", "candidate_vsqrt_12"⟩ rest
      (written_bound "candidate_vfma_88" (by decide +kernel)) (written_bound "candidate_vsqrt_12" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r152", "candidate_vsqrt_12", "candidate_vfma_89"⟩ rest
      (written_bound "candidate_vsqrt_12" (by decide +kernel)) (written_bound "candidate_vfma_89" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r153", "candidate_vfma_89", "candidate_vadd_12"⟩ rest
      (written_bound "candidate_vfma_89" (by decide +kernel)) (written_bound "candidate_vadd_12" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r154", "candidate_vfma_85", "candidate_vadd_12", "candidate_vdiv_12"⟩ rest
      (written_bound "candidate_vfma_85" (by decide +kernel)) (written_bound "candidate_vadd_12" (by decide +kernel)) (written_bound "candidate_vdiv_12" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r155", "candidate_vdiv_12", "candidate_vfma_84", "candidate_vfma_90"⟩ rest
      (written_bound "candidate_vdiv_12" (by decide +kernel)) (written_bound "candidate_vfma_84" (by decide +kernel)) (written_bound "candidate_vfma_90" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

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
  ["candidate_vto_copy_13", "candidate_vfma_91", "candidate_vsub_13", "candidate_vfma_92", "candidate_vfma_93", "candidate_vfma_94", "candidate_vfma_95", "candidate_vsqrt_13", "candidate_vfma_96", "candidate_vadd_13", "candidate_vdiv_13", "candidate_vfma_97", "candidate_vto_copy_14", "candidate_vfma_98", "candidate_vsub_14", "candidate_vfma_99", "candidate_vfma_100", "candidate_vfma_101", "candidate_vfma_102", "candidate_vsqrt_14", "candidate_vfma_103", "candidate_vadd_14", "candidate_vdiv_14", "candidate_vfma_104", "candidate_vto_copy_15", "candidate_vfma_105", "candidate_vsub_15", "candidate_vfma_106", "candidate_vfma_107", "candidate_vfma_108", "candidate_vfma_109", "candidate_vsqrt_15", "candidate_vfma_110", "candidate_vadd_15", "candidate_vdiv_15", "candidate_vfma_111", "candidate_vto_copy_16", "candidate_vfma_112", "candidate_vsub_16", "candidate_vfma_113", "candidate_vfma_114", "candidate_vfma_115", "candidate_vfma_116", "candidate_vsqrt_16", "candidate_vfma_117", "candidate_vadd_16", "candidate_vdiv_16", "candidate_vfma_118"]

private theorem source_regions :
    (interface.buffers.drop 448).take 48 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows13 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r156", "input0", "candidate_vto_copy_13", 6656⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_13" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r157", "parameter0", "candidate_vfma_91", 6656⟩ rest
      parameter_bound (written_bound "candidate_vfma_91" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r158", "candidate_vto_copy_13", "candidate_vsub_13"⟩ rest
      (written_bound "candidate_vto_copy_13" (by decide +kernel)) (written_bound "candidate_vsub_13" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r159", "candidate_vsub_13", "candidate_vfma_92"⟩ rest
      (written_bound "candidate_vsub_13" (by decide +kernel)) (written_bound "candidate_vfma_92" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r160", "candidate_vto_copy_13", "candidate_vfma_93"⟩ rest
      (written_bound "candidate_vto_copy_13" (by decide +kernel)) (written_bound "candidate_vfma_93" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r161", "candidate_vfma_94"⟩ rest
      (written_bound "candidate_vfma_94" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r162", "candidate_vfma_93", "candidate_vfma_94", "candidate_vfma_95"⟩ rest
      (written_bound "candidate_vfma_93" (by decide +kernel)) (written_bound "candidate_vfma_94" (by decide +kernel)) (written_bound "candidate_vfma_95" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r163", "candidate_vfma_95", "candidate_vsqrt_13"⟩ rest
      (written_bound "candidate_vfma_95" (by decide +kernel)) (written_bound "candidate_vsqrt_13" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r164", "candidate_vsqrt_13", "candidate_vfma_96"⟩ rest
      (written_bound "candidate_vsqrt_13" (by decide +kernel)) (written_bound "candidate_vfma_96" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r165", "candidate_vfma_96", "candidate_vadd_13"⟩ rest
      (written_bound "candidate_vfma_96" (by decide +kernel)) (written_bound "candidate_vadd_13" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r166", "candidate_vfma_92", "candidate_vadd_13", "candidate_vdiv_13"⟩ rest
      (written_bound "candidate_vfma_92" (by decide +kernel)) (written_bound "candidate_vadd_13" (by decide +kernel)) (written_bound "candidate_vdiv_13" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r167", "candidate_vdiv_13", "candidate_vfma_91", "candidate_vfma_97"⟩ rest
      (written_bound "candidate_vdiv_13" (by decide +kernel)) (written_bound "candidate_vfma_91" (by decide +kernel)) (written_bound "candidate_vfma_97" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r168", "input0", "candidate_vto_copy_14", 7168⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_14" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r169", "parameter0", "candidate_vfma_98", 7168⟩ rest
      parameter_bound (written_bound "candidate_vfma_98" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r170", "candidate_vto_copy_14", "candidate_vsub_14"⟩ rest
      (written_bound "candidate_vto_copy_14" (by decide +kernel)) (written_bound "candidate_vsub_14" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r171", "candidate_vsub_14", "candidate_vfma_99"⟩ rest
      (written_bound "candidate_vsub_14" (by decide +kernel)) (written_bound "candidate_vfma_99" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r172", "candidate_vto_copy_14", "candidate_vfma_100"⟩ rest
      (written_bound "candidate_vto_copy_14" (by decide +kernel)) (written_bound "candidate_vfma_100" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r173", "candidate_vfma_101"⟩ rest
      (written_bound "candidate_vfma_101" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r174", "candidate_vfma_100", "candidate_vfma_101", "candidate_vfma_102"⟩ rest
      (written_bound "candidate_vfma_100" (by decide +kernel)) (written_bound "candidate_vfma_101" (by decide +kernel)) (written_bound "candidate_vfma_102" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r175", "candidate_vfma_102", "candidate_vsqrt_14"⟩ rest
      (written_bound "candidate_vfma_102" (by decide +kernel)) (written_bound "candidate_vsqrt_14" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r176", "candidate_vsqrt_14", "candidate_vfma_103"⟩ rest
      (written_bound "candidate_vsqrt_14" (by decide +kernel)) (written_bound "candidate_vfma_103" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r177", "candidate_vfma_103", "candidate_vadd_14"⟩ rest
      (written_bound "candidate_vfma_103" (by decide +kernel)) (written_bound "candidate_vadd_14" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r178", "candidate_vfma_99", "candidate_vadd_14", "candidate_vdiv_14"⟩ rest
      (written_bound "candidate_vfma_99" (by decide +kernel)) (written_bound "candidate_vadd_14" (by decide +kernel)) (written_bound "candidate_vdiv_14" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r179", "candidate_vdiv_14", "candidate_vfma_98", "candidate_vfma_104"⟩ rest
      (written_bound "candidate_vdiv_14" (by decide +kernel)) (written_bound "candidate_vfma_98" (by decide +kernel)) (written_bound "candidate_vfma_104" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r180", "input0", "candidate_vto_copy_15", 7680⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_15" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r181", "parameter0", "candidate_vfma_105", 7680⟩ rest
      parameter_bound (written_bound "candidate_vfma_105" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r182", "candidate_vto_copy_15", "candidate_vsub_15"⟩ rest
      (written_bound "candidate_vto_copy_15" (by decide +kernel)) (written_bound "candidate_vsub_15" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r183", "candidate_vsub_15", "candidate_vfma_106"⟩ rest
      (written_bound "candidate_vsub_15" (by decide +kernel)) (written_bound "candidate_vfma_106" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r184", "candidate_vto_copy_15", "candidate_vfma_107"⟩ rest
      (written_bound "candidate_vto_copy_15" (by decide +kernel)) (written_bound "candidate_vfma_107" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r185", "candidate_vfma_108"⟩ rest
      (written_bound "candidate_vfma_108" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r186", "candidate_vfma_107", "candidate_vfma_108", "candidate_vfma_109"⟩ rest
      (written_bound "candidate_vfma_107" (by decide +kernel)) (written_bound "candidate_vfma_108" (by decide +kernel)) (written_bound "candidate_vfma_109" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r187", "candidate_vfma_109", "candidate_vsqrt_15"⟩ rest
      (written_bound "candidate_vfma_109" (by decide +kernel)) (written_bound "candidate_vsqrt_15" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r188", "candidate_vsqrt_15", "candidate_vfma_110"⟩ rest
      (written_bound "candidate_vsqrt_15" (by decide +kernel)) (written_bound "candidate_vfma_110" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r189", "candidate_vfma_110", "candidate_vadd_15"⟩ rest
      (written_bound "candidate_vfma_110" (by decide +kernel)) (written_bound "candidate_vadd_15" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r190", "candidate_vfma_106", "candidate_vadd_15", "candidate_vdiv_15"⟩ rest
      (written_bound "candidate_vfma_106" (by decide +kernel)) (written_bound "candidate_vadd_15" (by decide +kernel)) (written_bound "candidate_vdiv_15" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r191", "candidate_vdiv_15", "candidate_vfma_105", "candidate_vfma_111"⟩ rest
      (written_bound "candidate_vdiv_15" (by decide +kernel)) (written_bound "candidate_vfma_105" (by decide +kernel)) (written_bound "candidate_vfma_111" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r192", "input0", "candidate_vto_copy_16", 8192⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_16" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r193", "parameter0", "candidate_vfma_112", 8192⟩ rest
      parameter_bound (written_bound "candidate_vfma_112" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r194", "candidate_vto_copy_16", "candidate_vsub_16"⟩ rest
      (written_bound "candidate_vto_copy_16" (by decide +kernel)) (written_bound "candidate_vsub_16" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r195", "candidate_vsub_16", "candidate_vfma_113"⟩ rest
      (written_bound "candidate_vsub_16" (by decide +kernel)) (written_bound "candidate_vfma_113" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r196", "candidate_vto_copy_16", "candidate_vfma_114"⟩ rest
      (written_bound "candidate_vto_copy_16" (by decide +kernel)) (written_bound "candidate_vfma_114" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r197", "candidate_vfma_115"⟩ rest
      (written_bound "candidate_vfma_115" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r198", "candidate_vfma_114", "candidate_vfma_115", "candidate_vfma_116"⟩ rest
      (written_bound "candidate_vfma_114" (by decide +kernel)) (written_bound "candidate_vfma_115" (by decide +kernel)) (written_bound "candidate_vfma_116" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r199", "candidate_vfma_116", "candidate_vsqrt_16"⟩ rest
      (written_bound "candidate_vfma_116" (by decide +kernel)) (written_bound "candidate_vsqrt_16" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r200", "candidate_vsqrt_16", "candidate_vfma_117"⟩ rest
      (written_bound "candidate_vsqrt_16" (by decide +kernel)) (written_bound "candidate_vfma_117" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r201", "candidate_vfma_117", "candidate_vadd_16"⟩ rest
      (written_bound "candidate_vfma_117" (by decide +kernel)) (written_bound "candidate_vadd_16" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r202", "candidate_vfma_113", "candidate_vadd_16", "candidate_vdiv_16"⟩ rest
      (written_bound "candidate_vfma_113" (by decide +kernel)) (written_bound "candidate_vadd_16" (by decide +kernel)) (written_bound "candidate_vdiv_16" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r203", "candidate_vdiv_16", "candidate_vfma_112", "candidate_vfma_118"⟩ rest
      (written_bound "candidate_vdiv_16" (by decide +kernel)) (written_bound "candidate_vfma_112" (by decide +kernel)) (written_bound "candidate_vfma_118" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

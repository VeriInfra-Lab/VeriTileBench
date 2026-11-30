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
  ["candidate_vto_copy_17", "candidate_vfma_119", "candidate_vsub_17", "candidate_vfma_120", "candidate_vfma_121", "candidate_vfma_122", "candidate_vfma_123", "candidate_vsqrt_17", "candidate_vfma_124", "candidate_vadd_17", "candidate_vdiv_17", "candidate_vfma_125", "candidate_vto_copy_18", "candidate_vfma_126", "candidate_vsub_18", "candidate_vfma_127", "candidate_vfma_128", "candidate_vfma_129", "candidate_vfma_130", "candidate_vsqrt_18", "candidate_vfma_131", "candidate_vadd_18", "candidate_vdiv_18", "candidate_vfma_132", "candidate_vto_copy_19", "candidate_vfma_133", "candidate_vsub_19", "candidate_vfma_134", "candidate_vfma_135", "candidate_vfma_136", "candidate_vfma_137", "candidate_vsqrt_19", "candidate_vfma_138", "candidate_vadd_19", "candidate_vdiv_19", "candidate_vfma_139", "candidate_vto_copy_20", "candidate_vfma_140", "candidate_vsub_20", "candidate_vfma_141", "candidate_vfma_142", "candidate_vfma_143", "candidate_vfma_144", "candidate_vsqrt_20", "candidate_vfma_145", "candidate_vadd_20", "candidate_vdiv_20", "candidate_vfma_146"]

private theorem source_regions :
    (interface.buffers.drop 496).take 48 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows17 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r204", "input0", "candidate_vto_copy_17", 8704⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_17" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r205", "parameter0", "candidate_vfma_119", 8704⟩ rest
      parameter_bound (written_bound "candidate_vfma_119" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r206", "candidate_vto_copy_17", "candidate_vsub_17"⟩ rest
      (written_bound "candidate_vto_copy_17" (by decide +kernel)) (written_bound "candidate_vsub_17" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r207", "candidate_vsub_17", "candidate_vfma_120"⟩ rest
      (written_bound "candidate_vsub_17" (by decide +kernel)) (written_bound "candidate_vfma_120" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r208", "candidate_vto_copy_17", "candidate_vfma_121"⟩ rest
      (written_bound "candidate_vto_copy_17" (by decide +kernel)) (written_bound "candidate_vfma_121" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r209", "candidate_vfma_122"⟩ rest
      (written_bound "candidate_vfma_122" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r210", "candidate_vfma_121", "candidate_vfma_122", "candidate_vfma_123"⟩ rest
      (written_bound "candidate_vfma_121" (by decide +kernel)) (written_bound "candidate_vfma_122" (by decide +kernel)) (written_bound "candidate_vfma_123" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r211", "candidate_vfma_123", "candidate_vsqrt_17"⟩ rest
      (written_bound "candidate_vfma_123" (by decide +kernel)) (written_bound "candidate_vsqrt_17" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r212", "candidate_vsqrt_17", "candidate_vfma_124"⟩ rest
      (written_bound "candidate_vsqrt_17" (by decide +kernel)) (written_bound "candidate_vfma_124" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r213", "candidate_vfma_124", "candidate_vadd_17"⟩ rest
      (written_bound "candidate_vfma_124" (by decide +kernel)) (written_bound "candidate_vadd_17" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r214", "candidate_vfma_120", "candidate_vadd_17", "candidate_vdiv_17"⟩ rest
      (written_bound "candidate_vfma_120" (by decide +kernel)) (written_bound "candidate_vadd_17" (by decide +kernel)) (written_bound "candidate_vdiv_17" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r215", "candidate_vdiv_17", "candidate_vfma_119", "candidate_vfma_125"⟩ rest
      (written_bound "candidate_vdiv_17" (by decide +kernel)) (written_bound "candidate_vfma_119" (by decide +kernel)) (written_bound "candidate_vfma_125" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r216", "input0", "candidate_vto_copy_18", 9216⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_18" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r217", "parameter0", "candidate_vfma_126", 9216⟩ rest
      parameter_bound (written_bound "candidate_vfma_126" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r218", "candidate_vto_copy_18", "candidate_vsub_18"⟩ rest
      (written_bound "candidate_vto_copy_18" (by decide +kernel)) (written_bound "candidate_vsub_18" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r219", "candidate_vsub_18", "candidate_vfma_127"⟩ rest
      (written_bound "candidate_vsub_18" (by decide +kernel)) (written_bound "candidate_vfma_127" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r220", "candidate_vto_copy_18", "candidate_vfma_128"⟩ rest
      (written_bound "candidate_vto_copy_18" (by decide +kernel)) (written_bound "candidate_vfma_128" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r221", "candidate_vfma_129"⟩ rest
      (written_bound "candidate_vfma_129" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r222", "candidate_vfma_128", "candidate_vfma_129", "candidate_vfma_130"⟩ rest
      (written_bound "candidate_vfma_128" (by decide +kernel)) (written_bound "candidate_vfma_129" (by decide +kernel)) (written_bound "candidate_vfma_130" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r223", "candidate_vfma_130", "candidate_vsqrt_18"⟩ rest
      (written_bound "candidate_vfma_130" (by decide +kernel)) (written_bound "candidate_vsqrt_18" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r224", "candidate_vsqrt_18", "candidate_vfma_131"⟩ rest
      (written_bound "candidate_vsqrt_18" (by decide +kernel)) (written_bound "candidate_vfma_131" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r225", "candidate_vfma_131", "candidate_vadd_18"⟩ rest
      (written_bound "candidate_vfma_131" (by decide +kernel)) (written_bound "candidate_vadd_18" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r226", "candidate_vfma_127", "candidate_vadd_18", "candidate_vdiv_18"⟩ rest
      (written_bound "candidate_vfma_127" (by decide +kernel)) (written_bound "candidate_vadd_18" (by decide +kernel)) (written_bound "candidate_vdiv_18" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r227", "candidate_vdiv_18", "candidate_vfma_126", "candidate_vfma_132"⟩ rest
      (written_bound "candidate_vdiv_18" (by decide +kernel)) (written_bound "candidate_vfma_126" (by decide +kernel)) (written_bound "candidate_vfma_132" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r228", "input0", "candidate_vto_copy_19", 9728⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_19" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r229", "parameter0", "candidate_vfma_133", 9728⟩ rest
      parameter_bound (written_bound "candidate_vfma_133" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r230", "candidate_vto_copy_19", "candidate_vsub_19"⟩ rest
      (written_bound "candidate_vto_copy_19" (by decide +kernel)) (written_bound "candidate_vsub_19" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r231", "candidate_vsub_19", "candidate_vfma_134"⟩ rest
      (written_bound "candidate_vsub_19" (by decide +kernel)) (written_bound "candidate_vfma_134" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r232", "candidate_vto_copy_19", "candidate_vfma_135"⟩ rest
      (written_bound "candidate_vto_copy_19" (by decide +kernel)) (written_bound "candidate_vfma_135" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r233", "candidate_vfma_136"⟩ rest
      (written_bound "candidate_vfma_136" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r234", "candidate_vfma_135", "candidate_vfma_136", "candidate_vfma_137"⟩ rest
      (written_bound "candidate_vfma_135" (by decide +kernel)) (written_bound "candidate_vfma_136" (by decide +kernel)) (written_bound "candidate_vfma_137" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r235", "candidate_vfma_137", "candidate_vsqrt_19"⟩ rest
      (written_bound "candidate_vfma_137" (by decide +kernel)) (written_bound "candidate_vsqrt_19" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r236", "candidate_vsqrt_19", "candidate_vfma_138"⟩ rest
      (written_bound "candidate_vsqrt_19" (by decide +kernel)) (written_bound "candidate_vfma_138" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r237", "candidate_vfma_138", "candidate_vadd_19"⟩ rest
      (written_bound "candidate_vfma_138" (by decide +kernel)) (written_bound "candidate_vadd_19" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r238", "candidate_vfma_134", "candidate_vadd_19", "candidate_vdiv_19"⟩ rest
      (written_bound "candidate_vfma_134" (by decide +kernel)) (written_bound "candidate_vadd_19" (by decide +kernel)) (written_bound "candidate_vdiv_19" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r239", "candidate_vdiv_19", "candidate_vfma_133", "candidate_vfma_139"⟩ rest
      (written_bound "candidate_vdiv_19" (by decide +kernel)) (written_bound "candidate_vfma_133" (by decide +kernel)) (written_bound "candidate_vfma_139" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r240", "input0", "candidate_vto_copy_20", 10240⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_20" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r241", "parameter0", "candidate_vfma_140", 10240⟩ rest
      parameter_bound (written_bound "candidate_vfma_140" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r242", "candidate_vto_copy_20", "candidate_vsub_20"⟩ rest
      (written_bound "candidate_vto_copy_20" (by decide +kernel)) (written_bound "candidate_vsub_20" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r243", "candidate_vsub_20", "candidate_vfma_141"⟩ rest
      (written_bound "candidate_vsub_20" (by decide +kernel)) (written_bound "candidate_vfma_141" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r244", "candidate_vto_copy_20", "candidate_vfma_142"⟩ rest
      (written_bound "candidate_vto_copy_20" (by decide +kernel)) (written_bound "candidate_vfma_142" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r245", "candidate_vfma_143"⟩ rest
      (written_bound "candidate_vfma_143" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r246", "candidate_vfma_142", "candidate_vfma_143", "candidate_vfma_144"⟩ rest
      (written_bound "candidate_vfma_142" (by decide +kernel)) (written_bound "candidate_vfma_143" (by decide +kernel)) (written_bound "candidate_vfma_144" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r247", "candidate_vfma_144", "candidate_vsqrt_20"⟩ rest
      (written_bound "candidate_vfma_144" (by decide +kernel)) (written_bound "candidate_vsqrt_20" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r248", "candidate_vsqrt_20", "candidate_vfma_145"⟩ rest
      (written_bound "candidate_vsqrt_20" (by decide +kernel)) (written_bound "candidate_vfma_145" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r249", "candidate_vfma_145", "candidate_vadd_20"⟩ rest
      (written_bound "candidate_vfma_145" (by decide +kernel)) (written_bound "candidate_vadd_20" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r250", "candidate_vfma_141", "candidate_vadd_20", "candidate_vdiv_20"⟩ rest
      (written_bound "candidate_vfma_141" (by decide +kernel)) (written_bound "candidate_vadd_20" (by decide +kernel)) (written_bound "candidate_vdiv_20" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r251", "candidate_vdiv_20", "candidate_vfma_140", "candidate_vfma_146"⟩ rest
      (written_bound "candidate_vdiv_20" (by decide +kernel)) (written_bound "candidate_vfma_140" (by decide +kernel)) (written_bound "candidate_vfma_146" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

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
  ["candidate_vto_copy_21", "candidate_vfma_147", "candidate_vsub_21", "candidate_vfma_148", "candidate_vfma_149", "candidate_vfma_150", "candidate_vfma_151", "candidate_vsqrt_21", "candidate_vfma_152", "candidate_vadd_21", "candidate_vdiv_21", "candidate_vfma_153", "candidate_vto_copy_22", "candidate_vfma_154", "candidate_vsub_22", "candidate_vfma_155", "candidate_vfma_156", "candidate_vfma_157", "candidate_vfma_158", "candidate_vsqrt_22", "candidate_vfma_159", "candidate_vadd_22", "candidate_vdiv_22", "candidate_vfma_160", "candidate_vto_copy_23", "candidate_vfma_161", "candidate_vsub_23", "candidate_vfma_162", "candidate_vfma_163", "candidate_vfma_164", "candidate_vfma_165", "candidate_vsqrt_23", "candidate_vfma_166", "candidate_vadd_23", "candidate_vdiv_23", "candidate_vfma_167", "candidate_vto_copy_24", "candidate_vfma_168", "candidate_vsub_24", "candidate_vfma_169", "candidate_vfma_170", "candidate_vfma_171", "candidate_vfma_172", "candidate_vsqrt_24", "candidate_vfma_173", "candidate_vadd_24", "candidate_vdiv_24", "candidate_vfma_174"]

private theorem source_regions :
    (interface.buffers.drop 544).take 48 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows21 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r252", "input0", "candidate_vto_copy_21", 10752⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_21" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r253", "parameter0", "candidate_vfma_147", 10752⟩ rest
      parameter_bound (written_bound "candidate_vfma_147" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r254", "candidate_vto_copy_21", "candidate_vsub_21"⟩ rest
      (written_bound "candidate_vto_copy_21" (by decide +kernel)) (written_bound "candidate_vsub_21" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r255", "candidate_vsub_21", "candidate_vfma_148"⟩ rest
      (written_bound "candidate_vsub_21" (by decide +kernel)) (written_bound "candidate_vfma_148" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r256", "candidate_vto_copy_21", "candidate_vfma_149"⟩ rest
      (written_bound "candidate_vto_copy_21" (by decide +kernel)) (written_bound "candidate_vfma_149" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r257", "candidate_vfma_150"⟩ rest
      (written_bound "candidate_vfma_150" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r258", "candidate_vfma_149", "candidate_vfma_150", "candidate_vfma_151"⟩ rest
      (written_bound "candidate_vfma_149" (by decide +kernel)) (written_bound "candidate_vfma_150" (by decide +kernel)) (written_bound "candidate_vfma_151" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r259", "candidate_vfma_151", "candidate_vsqrt_21"⟩ rest
      (written_bound "candidate_vfma_151" (by decide +kernel)) (written_bound "candidate_vsqrt_21" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r260", "candidate_vsqrt_21", "candidate_vfma_152"⟩ rest
      (written_bound "candidate_vsqrt_21" (by decide +kernel)) (written_bound "candidate_vfma_152" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r261", "candidate_vfma_152", "candidate_vadd_21"⟩ rest
      (written_bound "candidate_vfma_152" (by decide +kernel)) (written_bound "candidate_vadd_21" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r262", "candidate_vfma_148", "candidate_vadd_21", "candidate_vdiv_21"⟩ rest
      (written_bound "candidate_vfma_148" (by decide +kernel)) (written_bound "candidate_vadd_21" (by decide +kernel)) (written_bound "candidate_vdiv_21" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r263", "candidate_vdiv_21", "candidate_vfma_147", "candidate_vfma_153"⟩ rest
      (written_bound "candidate_vdiv_21" (by decide +kernel)) (written_bound "candidate_vfma_147" (by decide +kernel)) (written_bound "candidate_vfma_153" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r264", "input0", "candidate_vto_copy_22", 11264⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_22" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r265", "parameter0", "candidate_vfma_154", 11264⟩ rest
      parameter_bound (written_bound "candidate_vfma_154" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r266", "candidate_vto_copy_22", "candidate_vsub_22"⟩ rest
      (written_bound "candidate_vto_copy_22" (by decide +kernel)) (written_bound "candidate_vsub_22" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r267", "candidate_vsub_22", "candidate_vfma_155"⟩ rest
      (written_bound "candidate_vsub_22" (by decide +kernel)) (written_bound "candidate_vfma_155" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r268", "candidate_vto_copy_22", "candidate_vfma_156"⟩ rest
      (written_bound "candidate_vto_copy_22" (by decide +kernel)) (written_bound "candidate_vfma_156" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r269", "candidate_vfma_157"⟩ rest
      (written_bound "candidate_vfma_157" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r270", "candidate_vfma_156", "candidate_vfma_157", "candidate_vfma_158"⟩ rest
      (written_bound "candidate_vfma_156" (by decide +kernel)) (written_bound "candidate_vfma_157" (by decide +kernel)) (written_bound "candidate_vfma_158" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r271", "candidate_vfma_158", "candidate_vsqrt_22"⟩ rest
      (written_bound "candidate_vfma_158" (by decide +kernel)) (written_bound "candidate_vsqrt_22" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r272", "candidate_vsqrt_22", "candidate_vfma_159"⟩ rest
      (written_bound "candidate_vsqrt_22" (by decide +kernel)) (written_bound "candidate_vfma_159" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r273", "candidate_vfma_159", "candidate_vadd_22"⟩ rest
      (written_bound "candidate_vfma_159" (by decide +kernel)) (written_bound "candidate_vadd_22" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r274", "candidate_vfma_155", "candidate_vadd_22", "candidate_vdiv_22"⟩ rest
      (written_bound "candidate_vfma_155" (by decide +kernel)) (written_bound "candidate_vadd_22" (by decide +kernel)) (written_bound "candidate_vdiv_22" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r275", "candidate_vdiv_22", "candidate_vfma_154", "candidate_vfma_160"⟩ rest
      (written_bound "candidate_vdiv_22" (by decide +kernel)) (written_bound "candidate_vfma_154" (by decide +kernel)) (written_bound "candidate_vfma_160" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r276", "input0", "candidate_vto_copy_23", 11776⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_23" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r277", "parameter0", "candidate_vfma_161", 11776⟩ rest
      parameter_bound (written_bound "candidate_vfma_161" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r278", "candidate_vto_copy_23", "candidate_vsub_23"⟩ rest
      (written_bound "candidate_vto_copy_23" (by decide +kernel)) (written_bound "candidate_vsub_23" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r279", "candidate_vsub_23", "candidate_vfma_162"⟩ rest
      (written_bound "candidate_vsub_23" (by decide +kernel)) (written_bound "candidate_vfma_162" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r280", "candidate_vto_copy_23", "candidate_vfma_163"⟩ rest
      (written_bound "candidate_vto_copy_23" (by decide +kernel)) (written_bound "candidate_vfma_163" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r281", "candidate_vfma_164"⟩ rest
      (written_bound "candidate_vfma_164" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r282", "candidate_vfma_163", "candidate_vfma_164", "candidate_vfma_165"⟩ rest
      (written_bound "candidate_vfma_163" (by decide +kernel)) (written_bound "candidate_vfma_164" (by decide +kernel)) (written_bound "candidate_vfma_165" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r283", "candidate_vfma_165", "candidate_vsqrt_23"⟩ rest
      (written_bound "candidate_vfma_165" (by decide +kernel)) (written_bound "candidate_vsqrt_23" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r284", "candidate_vsqrt_23", "candidate_vfma_166"⟩ rest
      (written_bound "candidate_vsqrt_23" (by decide +kernel)) (written_bound "candidate_vfma_166" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r285", "candidate_vfma_166", "candidate_vadd_23"⟩ rest
      (written_bound "candidate_vfma_166" (by decide +kernel)) (written_bound "candidate_vadd_23" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r286", "candidate_vfma_162", "candidate_vadd_23", "candidate_vdiv_23"⟩ rest
      (written_bound "candidate_vfma_162" (by decide +kernel)) (written_bound "candidate_vadd_23" (by decide +kernel)) (written_bound "candidate_vdiv_23" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r287", "candidate_vdiv_23", "candidate_vfma_161", "candidate_vfma_167"⟩ rest
      (written_bound "candidate_vdiv_23" (by decide +kernel)) (written_bound "candidate_vfma_161" (by decide +kernel)) (written_bound "candidate_vfma_167" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r288", "input0", "candidate_vto_copy_24", 12288⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_24" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r289", "parameter0", "candidate_vfma_168", 12288⟩ rest
      parameter_bound (written_bound "candidate_vfma_168" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r290", "candidate_vto_copy_24", "candidate_vsub_24"⟩ rest
      (written_bound "candidate_vto_copy_24" (by decide +kernel)) (written_bound "candidate_vsub_24" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r291", "candidate_vsub_24", "candidate_vfma_169"⟩ rest
      (written_bound "candidate_vsub_24" (by decide +kernel)) (written_bound "candidate_vfma_169" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r292", "candidate_vto_copy_24", "candidate_vfma_170"⟩ rest
      (written_bound "candidate_vto_copy_24" (by decide +kernel)) (written_bound "candidate_vfma_170" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r293", "candidate_vfma_171"⟩ rest
      (written_bound "candidate_vfma_171" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r294", "candidate_vfma_170", "candidate_vfma_171", "candidate_vfma_172"⟩ rest
      (written_bound "candidate_vfma_170" (by decide +kernel)) (written_bound "candidate_vfma_171" (by decide +kernel)) (written_bound "candidate_vfma_172" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r295", "candidate_vfma_172", "candidate_vsqrt_24"⟩ rest
      (written_bound "candidate_vfma_172" (by decide +kernel)) (written_bound "candidate_vsqrt_24" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r296", "candidate_vsqrt_24", "candidate_vfma_173"⟩ rest
      (written_bound "candidate_vsqrt_24" (by decide +kernel)) (written_bound "candidate_vfma_173" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r297", "candidate_vfma_173", "candidate_vadd_24"⟩ rest
      (written_bound "candidate_vfma_173" (by decide +kernel)) (written_bound "candidate_vadd_24" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r298", "candidate_vfma_169", "candidate_vadd_24", "candidate_vdiv_24"⟩ rest
      (written_bound "candidate_vfma_169" (by decide +kernel)) (written_bound "candidate_vadd_24" (by decide +kernel)) (written_bound "candidate_vdiv_24" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r299", "candidate_vdiv_24", "candidate_vfma_168", "candidate_vfma_174"⟩ rest
      (written_bound "candidate_vdiv_24" (by decide +kernel)) (written_bound "candidate_vfma_168" (by decide +kernel)) (written_bound "candidate_vfma_174" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

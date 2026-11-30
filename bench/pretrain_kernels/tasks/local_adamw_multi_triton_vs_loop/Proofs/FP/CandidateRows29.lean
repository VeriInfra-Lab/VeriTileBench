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
  ["candidate_vto_copy_29", "candidate_vfma_203", "candidate_vsub_29", "candidate_vfma_204", "candidate_vfma_205", "candidate_vfma_206", "candidate_vfma_207", "candidate_vsqrt_29", "candidate_vfma_208", "candidate_vadd_29", "candidate_vdiv_29", "candidate_vfma_209", "candidate_vto_copy_30", "candidate_vfma_210", "candidate_vsub_30", "candidate_vfma_211", "candidate_vfma_212", "candidate_vfma_213", "candidate_vfma_214", "candidate_vsqrt_30", "candidate_vfma_215", "candidate_vadd_30", "candidate_vdiv_30", "candidate_vfma_216", "candidate_vto_copy_31", "candidate_vfma_217", "candidate_vsub_31", "candidate_vfma_218", "candidate_vfma_219", "candidate_vfma_220", "candidate_vfma_221", "candidate_vsqrt_31", "candidate_vfma_222", "candidate_vadd_31", "candidate_vdiv_31", "candidate_vfma_223"]

private theorem source_regions :
    (interface.buffers.drop 640).take 36 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows29 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r348", "input0", "candidate_vto_copy_29", 14848⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_29" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r349", "parameter0", "candidate_vfma_203", 14848⟩ rest
      parameter_bound (written_bound "candidate_vfma_203" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r350", "candidate_vto_copy_29", "candidate_vsub_29"⟩ rest
      (written_bound "candidate_vto_copy_29" (by decide +kernel)) (written_bound "candidate_vsub_29" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r351", "candidate_vsub_29", "candidate_vfma_204"⟩ rest
      (written_bound "candidate_vsub_29" (by decide +kernel)) (written_bound "candidate_vfma_204" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r352", "candidate_vto_copy_29", "candidate_vfma_205"⟩ rest
      (written_bound "candidate_vto_copy_29" (by decide +kernel)) (written_bound "candidate_vfma_205" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r353", "candidate_vfma_206"⟩ rest
      (written_bound "candidate_vfma_206" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r354", "candidate_vfma_205", "candidate_vfma_206", "candidate_vfma_207"⟩ rest
      (written_bound "candidate_vfma_205" (by decide +kernel)) (written_bound "candidate_vfma_206" (by decide +kernel)) (written_bound "candidate_vfma_207" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r355", "candidate_vfma_207", "candidate_vsqrt_29"⟩ rest
      (written_bound "candidate_vfma_207" (by decide +kernel)) (written_bound "candidate_vsqrt_29" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r356", "candidate_vsqrt_29", "candidate_vfma_208"⟩ rest
      (written_bound "candidate_vsqrt_29" (by decide +kernel)) (written_bound "candidate_vfma_208" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r357", "candidate_vfma_208", "candidate_vadd_29"⟩ rest
      (written_bound "candidate_vfma_208" (by decide +kernel)) (written_bound "candidate_vadd_29" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r358", "candidate_vfma_204", "candidate_vadd_29", "candidate_vdiv_29"⟩ rest
      (written_bound "candidate_vfma_204" (by decide +kernel)) (written_bound "candidate_vadd_29" (by decide +kernel)) (written_bound "candidate_vdiv_29" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r359", "candidate_vdiv_29", "candidate_vfma_203", "candidate_vfma_209"⟩ rest
      (written_bound "candidate_vdiv_29" (by decide +kernel)) (written_bound "candidate_vfma_203" (by decide +kernel)) (written_bound "candidate_vfma_209" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r360", "input0", "candidate_vto_copy_30", 15360⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_30" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r361", "parameter0", "candidate_vfma_210", 15360⟩ rest
      parameter_bound (written_bound "candidate_vfma_210" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r362", "candidate_vto_copy_30", "candidate_vsub_30"⟩ rest
      (written_bound "candidate_vto_copy_30" (by decide +kernel)) (written_bound "candidate_vsub_30" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r363", "candidate_vsub_30", "candidate_vfma_211"⟩ rest
      (written_bound "candidate_vsub_30" (by decide +kernel)) (written_bound "candidate_vfma_211" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r364", "candidate_vto_copy_30", "candidate_vfma_212"⟩ rest
      (written_bound "candidate_vto_copy_30" (by decide +kernel)) (written_bound "candidate_vfma_212" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r365", "candidate_vfma_213"⟩ rest
      (written_bound "candidate_vfma_213" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r366", "candidate_vfma_212", "candidate_vfma_213", "candidate_vfma_214"⟩ rest
      (written_bound "candidate_vfma_212" (by decide +kernel)) (written_bound "candidate_vfma_213" (by decide +kernel)) (written_bound "candidate_vfma_214" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r367", "candidate_vfma_214", "candidate_vsqrt_30"⟩ rest
      (written_bound "candidate_vfma_214" (by decide +kernel)) (written_bound "candidate_vsqrt_30" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r368", "candidate_vsqrt_30", "candidate_vfma_215"⟩ rest
      (written_bound "candidate_vsqrt_30" (by decide +kernel)) (written_bound "candidate_vfma_215" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r369", "candidate_vfma_215", "candidate_vadd_30"⟩ rest
      (written_bound "candidate_vfma_215" (by decide +kernel)) (written_bound "candidate_vadd_30" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r370", "candidate_vfma_211", "candidate_vadd_30", "candidate_vdiv_30"⟩ rest
      (written_bound "candidate_vfma_211" (by decide +kernel)) (written_bound "candidate_vadd_30" (by decide +kernel)) (written_bound "candidate_vdiv_30" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r371", "candidate_vdiv_30", "candidate_vfma_210", "candidate_vfma_216"⟩ rest
      (written_bound "candidate_vdiv_30" (by decide +kernel)) (written_bound "candidate_vfma_210" (by decide +kernel)) (written_bound "candidate_vfma_216" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r372", "input0", "candidate_vto_copy_31", 15872⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_31" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r373", "parameter0", "candidate_vfma_217", 15872⟩ rest
      parameter_bound (written_bound "candidate_vfma_217" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r374", "candidate_vto_copy_31", "candidate_vsub_31"⟩ rest
      (written_bound "candidate_vto_copy_31" (by decide +kernel)) (written_bound "candidate_vsub_31" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r375", "candidate_vsub_31", "candidate_vfma_218"⟩ rest
      (written_bound "candidate_vsub_31" (by decide +kernel)) (written_bound "candidate_vfma_218" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r376", "candidate_vto_copy_31", "candidate_vfma_219"⟩ rest
      (written_bound "candidate_vto_copy_31" (by decide +kernel)) (written_bound "candidate_vfma_219" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r377", "candidate_vfma_220"⟩ rest
      (written_bound "candidate_vfma_220" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r378", "candidate_vfma_219", "candidate_vfma_220", "candidate_vfma_221"⟩ rest
      (written_bound "candidate_vfma_219" (by decide +kernel)) (written_bound "candidate_vfma_220" (by decide +kernel)) (written_bound "candidate_vfma_221" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r379", "candidate_vfma_221", "candidate_vsqrt_31"⟩ rest
      (written_bound "candidate_vfma_221" (by decide +kernel)) (written_bound "candidate_vsqrt_31" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r380", "candidate_vsqrt_31", "candidate_vfma_222"⟩ rest
      (written_bound "candidate_vsqrt_31" (by decide +kernel)) (written_bound "candidate_vfma_222" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r381", "candidate_vfma_222", "candidate_vadd_31"⟩ rest
      (written_bound "candidate_vfma_222" (by decide +kernel)) (written_bound "candidate_vadd_31" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r382", "candidate_vfma_218", "candidate_vadd_31", "candidate_vdiv_31"⟩ rest
      (written_bound "candidate_vfma_218" (by decide +kernel)) (written_bound "candidate_vadd_31" (by decide +kernel)) (written_bound "candidate_vdiv_31" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r383", "candidate_vdiv_31", "candidate_vfma_217", "candidate_vfma_223"⟩ rest
      (written_bound "candidate_vdiv_31" (by decide +kernel)) (written_bound "candidate_vfma_217" (by decide +kernel)) (written_bound "candidate_vfma_223" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

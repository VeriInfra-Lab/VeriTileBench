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
  ["candidate_vto_copy_1", "candidate_vfma_7", "candidate_vsub_1", "candidate_vfma_8", "candidate_vfma_9", "candidate_vfma_10", "candidate_vfma_11", "candidate_vsqrt_1", "candidate_vfma_12", "candidate_vadd_1", "candidate_vdiv_1", "candidate_vfma_13", "candidate_vto_copy_2", "candidate_vfma_14", "candidate_vsub_2", "candidate_vfma_15", "candidate_vfma_16", "candidate_vfma_17", "candidate_vfma_18", "candidate_vsqrt_2", "candidate_vfma_19", "candidate_vadd_2", "candidate_vdiv_2", "candidate_vfma_20", "candidate_vto_copy_3", "candidate_vfma_21", "candidate_vsub_3", "candidate_vfma_22", "candidate_vfma_23", "candidate_vfma_24", "candidate_vfma_25", "candidate_vsqrt_3", "candidate_vfma_26", "candidate_vadd_3", "candidate_vdiv_3", "candidate_vfma_27", "candidate_vto_copy_4", "candidate_vfma_28", "candidate_vsub_4", "candidate_vfma_29", "candidate_vfma_30", "candidate_vfma_31", "candidate_vfma_32", "candidate_vsqrt_4", "candidate_vfma_33", "candidate_vadd_4", "candidate_vdiv_4", "candidate_vfma_34"]

private theorem source_regions :
    (interface.buffers.drop 304).take 48 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows01 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r12", "input0", "candidate_vto_copy_1", 512⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_1" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r13", "parameter0", "candidate_vfma_7", 512⟩ rest
      parameter_bound (written_bound "candidate_vfma_7" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r14", "candidate_vto_copy_1", "candidate_vsub_1"⟩ rest
      (written_bound "candidate_vto_copy_1" (by decide +kernel)) (written_bound "candidate_vsub_1" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r15", "candidate_vsub_1", "candidate_vfma_8"⟩ rest
      (written_bound "candidate_vsub_1" (by decide +kernel)) (written_bound "candidate_vfma_8" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r16", "candidate_vto_copy_1", "candidate_vfma_9"⟩ rest
      (written_bound "candidate_vto_copy_1" (by decide +kernel)) (written_bound "candidate_vfma_9" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r17", "candidate_vfma_10"⟩ rest
      (written_bound "candidate_vfma_10" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r18", "candidate_vfma_9", "candidate_vfma_10", "candidate_vfma_11"⟩ rest
      (written_bound "candidate_vfma_9" (by decide +kernel)) (written_bound "candidate_vfma_10" (by decide +kernel)) (written_bound "candidate_vfma_11" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r19", "candidate_vfma_11", "candidate_vsqrt_1"⟩ rest
      (written_bound "candidate_vfma_11" (by decide +kernel)) (written_bound "candidate_vsqrt_1" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r20", "candidate_vsqrt_1", "candidate_vfma_12"⟩ rest
      (written_bound "candidate_vsqrt_1" (by decide +kernel)) (written_bound "candidate_vfma_12" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r21", "candidate_vfma_12", "candidate_vadd_1"⟩ rest
      (written_bound "candidate_vfma_12" (by decide +kernel)) (written_bound "candidate_vadd_1" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r22", "candidate_vfma_8", "candidate_vadd_1", "candidate_vdiv_1"⟩ rest
      (written_bound "candidate_vfma_8" (by decide +kernel)) (written_bound "candidate_vadd_1" (by decide +kernel)) (written_bound "candidate_vdiv_1" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r23", "candidate_vdiv_1", "candidate_vfma_7", "candidate_vfma_13"⟩ rest
      (written_bound "candidate_vdiv_1" (by decide +kernel)) (written_bound "candidate_vfma_7" (by decide +kernel)) (written_bound "candidate_vfma_13" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r24", "input0", "candidate_vto_copy_2", 1024⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_2" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r25", "parameter0", "candidate_vfma_14", 1024⟩ rest
      parameter_bound (written_bound "candidate_vfma_14" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r26", "candidate_vto_copy_2", "candidate_vsub_2"⟩ rest
      (written_bound "candidate_vto_copy_2" (by decide +kernel)) (written_bound "candidate_vsub_2" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r27", "candidate_vsub_2", "candidate_vfma_15"⟩ rest
      (written_bound "candidate_vsub_2" (by decide +kernel)) (written_bound "candidate_vfma_15" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r28", "candidate_vto_copy_2", "candidate_vfma_16"⟩ rest
      (written_bound "candidate_vto_copy_2" (by decide +kernel)) (written_bound "candidate_vfma_16" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r29", "candidate_vfma_17"⟩ rest
      (written_bound "candidate_vfma_17" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r30", "candidate_vfma_16", "candidate_vfma_17", "candidate_vfma_18"⟩ rest
      (written_bound "candidate_vfma_16" (by decide +kernel)) (written_bound "candidate_vfma_17" (by decide +kernel)) (written_bound "candidate_vfma_18" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r31", "candidate_vfma_18", "candidate_vsqrt_2"⟩ rest
      (written_bound "candidate_vfma_18" (by decide +kernel)) (written_bound "candidate_vsqrt_2" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r32", "candidate_vsqrt_2", "candidate_vfma_19"⟩ rest
      (written_bound "candidate_vsqrt_2" (by decide +kernel)) (written_bound "candidate_vfma_19" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r33", "candidate_vfma_19", "candidate_vadd_2"⟩ rest
      (written_bound "candidate_vfma_19" (by decide +kernel)) (written_bound "candidate_vadd_2" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r34", "candidate_vfma_15", "candidate_vadd_2", "candidate_vdiv_2"⟩ rest
      (written_bound "candidate_vfma_15" (by decide +kernel)) (written_bound "candidate_vadd_2" (by decide +kernel)) (written_bound "candidate_vdiv_2" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r35", "candidate_vdiv_2", "candidate_vfma_14", "candidate_vfma_20"⟩ rest
      (written_bound "candidate_vdiv_2" (by decide +kernel)) (written_bound "candidate_vfma_14" (by decide +kernel)) (written_bound "candidate_vfma_20" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r36", "input0", "candidate_vto_copy_3", 1536⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_3" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r37", "parameter0", "candidate_vfma_21", 1536⟩ rest
      parameter_bound (written_bound "candidate_vfma_21" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r38", "candidate_vto_copy_3", "candidate_vsub_3"⟩ rest
      (written_bound "candidate_vto_copy_3" (by decide +kernel)) (written_bound "candidate_vsub_3" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r39", "candidate_vsub_3", "candidate_vfma_22"⟩ rest
      (written_bound "candidate_vsub_3" (by decide +kernel)) (written_bound "candidate_vfma_22" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r40", "candidate_vto_copy_3", "candidate_vfma_23"⟩ rest
      (written_bound "candidate_vto_copy_3" (by decide +kernel)) (written_bound "candidate_vfma_23" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r41", "candidate_vfma_24"⟩ rest
      (written_bound "candidate_vfma_24" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r42", "candidate_vfma_23", "candidate_vfma_24", "candidate_vfma_25"⟩ rest
      (written_bound "candidate_vfma_23" (by decide +kernel)) (written_bound "candidate_vfma_24" (by decide +kernel)) (written_bound "candidate_vfma_25" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r43", "candidate_vfma_25", "candidate_vsqrt_3"⟩ rest
      (written_bound "candidate_vfma_25" (by decide +kernel)) (written_bound "candidate_vsqrt_3" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r44", "candidate_vsqrt_3", "candidate_vfma_26"⟩ rest
      (written_bound "candidate_vsqrt_3" (by decide +kernel)) (written_bound "candidate_vfma_26" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r45", "candidate_vfma_26", "candidate_vadd_3"⟩ rest
      (written_bound "candidate_vfma_26" (by decide +kernel)) (written_bound "candidate_vadd_3" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r46", "candidate_vfma_22", "candidate_vadd_3", "candidate_vdiv_3"⟩ rest
      (written_bound "candidate_vfma_22" (by decide +kernel)) (written_bound "candidate_vadd_3" (by decide +kernel)) (written_bound "candidate_vdiv_3" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r47", "candidate_vdiv_3", "candidate_vfma_21", "candidate_vfma_27"⟩ rest
      (written_bound "candidate_vdiv_3" (by decide +kernel)) (written_bound "candidate_vfma_21" (by decide +kernel)) (written_bound "candidate_vfma_27" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r48", "input0", "candidate_vto_copy_4", 2048⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_4" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r49", "parameter0", "candidate_vfma_28", 2048⟩ rest
      parameter_bound (written_bound "candidate_vfma_28" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r50", "candidate_vto_copy_4", "candidate_vsub_4"⟩ rest
      (written_bound "candidate_vto_copy_4" (by decide +kernel)) (written_bound "candidate_vsub_4" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r51", "candidate_vsub_4", "candidate_vfma_29"⟩ rest
      (written_bound "candidate_vsub_4" (by decide +kernel)) (written_bound "candidate_vfma_29" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r52", "candidate_vto_copy_4", "candidate_vfma_30"⟩ rest
      (written_bound "candidate_vto_copy_4" (by decide +kernel)) (written_bound "candidate_vfma_30" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r53", "candidate_vfma_31"⟩ rest
      (written_bound "candidate_vfma_31" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r54", "candidate_vfma_30", "candidate_vfma_31", "candidate_vfma_32"⟩ rest
      (written_bound "candidate_vfma_30" (by decide +kernel)) (written_bound "candidate_vfma_31" (by decide +kernel)) (written_bound "candidate_vfma_32" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r55", "candidate_vfma_32", "candidate_vsqrt_4"⟩ rest
      (written_bound "candidate_vfma_32" (by decide +kernel)) (written_bound "candidate_vsqrt_4" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r56", "candidate_vsqrt_4", "candidate_vfma_33"⟩ rest
      (written_bound "candidate_vsqrt_4" (by decide +kernel)) (written_bound "candidate_vfma_33" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r57", "candidate_vfma_33", "candidate_vadd_4"⟩ rest
      (written_bound "candidate_vfma_33" (by decide +kernel)) (written_bound "candidate_vadd_4" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r58", "candidate_vfma_29", "candidate_vadd_4", "candidate_vdiv_4"⟩ rest
      (written_bound "candidate_vfma_29" (by decide +kernel)) (written_bound "candidate_vadd_4" (by decide +kernel)) (written_bound "candidate_vdiv_4" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r59", "candidate_vdiv_4", "candidate_vfma_28", "candidate_vfma_34"⟩ rest
      (written_bound "candidate_vdiv_4" (by decide +kernel)) (written_bound "candidate_vfma_28" (by decide +kernel)) (written_bound "candidate_vfma_34" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

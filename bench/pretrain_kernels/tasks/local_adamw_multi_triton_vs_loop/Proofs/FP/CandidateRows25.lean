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
  ["candidate_vto_copy_25", "candidate_vfma_175", "candidate_vsub_25", "candidate_vfma_176", "candidate_vfma_177", "candidate_vfma_178", "candidate_vfma_179", "candidate_vsqrt_25", "candidate_vfma_180", "candidate_vadd_25", "candidate_vdiv_25", "candidate_vfma_181", "candidate_vto_copy_26", "candidate_vfma_182", "candidate_vsub_26", "candidate_vfma_183", "candidate_vfma_184", "candidate_vfma_185", "candidate_vfma_186", "candidate_vsqrt_26", "candidate_vfma_187", "candidate_vadd_26", "candidate_vdiv_26", "candidate_vfma_188", "candidate_vto_copy_27", "candidate_vfma_189", "candidate_vsub_27", "candidate_vfma_190", "candidate_vfma_191", "candidate_vfma_192", "candidate_vfma_193", "candidate_vsqrt_27", "candidate_vfma_194", "candidate_vadd_27", "candidate_vdiv_27", "candidate_vfma_195", "candidate_vto_copy_28", "candidate_vfma_196", "candidate_vsub_28", "candidate_vfma_197", "candidate_vfma_198", "candidate_vfma_199", "candidate_vfma_200", "candidate_vsqrt_28", "candidate_vfma_201", "candidate_vadd_28", "candidate_vdiv_28", "candidate_vfma_202"]

private theorem source_regions :
    (interface.buffers.drop 592).take 48 = writtenRegions := rfl

private theorem written_bound (r : RegionName) (member : r ∈ writtenRegions) : bounds r = 16384 := by
  rw [← source_regions] at member
  exact if_pos (List.mem_of_mem_drop (List.mem_of_mem_take member))

private theorem gradient_bound : bounds "input0" = 16384 :=
  declared_bound ⟨1,by decide +kernel⟩ "input0" rfl

private theorem parameter_bound : bounds "parameter0" = 16384 :=
  declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl

def candidateRows25 (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    CandidateRowStep0.plan ⟨"r300", "input0", "candidate_vto_copy_25", 12800⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_25" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r301", "parameter0", "candidate_vfma_175", 12800⟩ rest
      parameter_bound (written_bound "candidate_vfma_175" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r302", "candidate_vto_copy_25", "candidate_vsub_25"⟩ rest
      (written_bound "candidate_vto_copy_25" (by decide +kernel)) (written_bound "candidate_vsub_25" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r303", "candidate_vsub_25", "candidate_vfma_176"⟩ rest
      (written_bound "candidate_vsub_25" (by decide +kernel)) (written_bound "candidate_vfma_176" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r304", "candidate_vto_copy_25", "candidate_vfma_177"⟩ rest
      (written_bound "candidate_vto_copy_25" (by decide +kernel)) (written_bound "candidate_vfma_177" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r305", "candidate_vfma_178"⟩ rest
      (written_bound "candidate_vfma_178" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r306", "candidate_vfma_177", "candidate_vfma_178", "candidate_vfma_179"⟩ rest
      (written_bound "candidate_vfma_177" (by decide +kernel)) (written_bound "candidate_vfma_178" (by decide +kernel)) (written_bound "candidate_vfma_179" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r307", "candidate_vfma_179", "candidate_vsqrt_25"⟩ rest
      (written_bound "candidate_vfma_179" (by decide +kernel)) (written_bound "candidate_vsqrt_25" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r308", "candidate_vsqrt_25", "candidate_vfma_180"⟩ rest
      (written_bound "candidate_vsqrt_25" (by decide +kernel)) (written_bound "candidate_vfma_180" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r309", "candidate_vfma_180", "candidate_vadd_25"⟩ rest
      (written_bound "candidate_vfma_180" (by decide +kernel)) (written_bound "candidate_vadd_25" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r310", "candidate_vfma_176", "candidate_vadd_25", "candidate_vdiv_25"⟩ rest
      (written_bound "candidate_vfma_176" (by decide +kernel)) (written_bound "candidate_vadd_25" (by decide +kernel)) (written_bound "candidate_vdiv_25" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r311", "candidate_vdiv_25", "candidate_vfma_175", "candidate_vfma_181"⟩ rest
      (written_bound "candidate_vdiv_25" (by decide +kernel)) (written_bound "candidate_vfma_175" (by decide +kernel)) (written_bound "candidate_vfma_181" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r312", "input0", "candidate_vto_copy_26", 13312⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_26" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r313", "parameter0", "candidate_vfma_182", 13312⟩ rest
      parameter_bound (written_bound "candidate_vfma_182" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r314", "candidate_vto_copy_26", "candidate_vsub_26"⟩ rest
      (written_bound "candidate_vto_copy_26" (by decide +kernel)) (written_bound "candidate_vsub_26" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r315", "candidate_vsub_26", "candidate_vfma_183"⟩ rest
      (written_bound "candidate_vsub_26" (by decide +kernel)) (written_bound "candidate_vfma_183" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r316", "candidate_vto_copy_26", "candidate_vfma_184"⟩ rest
      (written_bound "candidate_vto_copy_26" (by decide +kernel)) (written_bound "candidate_vfma_184" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r317", "candidate_vfma_185"⟩ rest
      (written_bound "candidate_vfma_185" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r318", "candidate_vfma_184", "candidate_vfma_185", "candidate_vfma_186"⟩ rest
      (written_bound "candidate_vfma_184" (by decide +kernel)) (written_bound "candidate_vfma_185" (by decide +kernel)) (written_bound "candidate_vfma_186" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r319", "candidate_vfma_186", "candidate_vsqrt_26"⟩ rest
      (written_bound "candidate_vfma_186" (by decide +kernel)) (written_bound "candidate_vsqrt_26" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r320", "candidate_vsqrt_26", "candidate_vfma_187"⟩ rest
      (written_bound "candidate_vsqrt_26" (by decide +kernel)) (written_bound "candidate_vfma_187" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r321", "candidate_vfma_187", "candidate_vadd_26"⟩ rest
      (written_bound "candidate_vfma_187" (by decide +kernel)) (written_bound "candidate_vadd_26" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r322", "candidate_vfma_183", "candidate_vadd_26", "candidate_vdiv_26"⟩ rest
      (written_bound "candidate_vfma_183" (by decide +kernel)) (written_bound "candidate_vadd_26" (by decide +kernel)) (written_bound "candidate_vdiv_26" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r323", "candidate_vdiv_26", "candidate_vfma_182", "candidate_vfma_188"⟩ rest
      (written_bound "candidate_vdiv_26" (by decide +kernel)) (written_bound "candidate_vfma_182" (by decide +kernel)) (written_bound "candidate_vfma_188" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r324", "input0", "candidate_vto_copy_27", 13824⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_27" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r325", "parameter0", "candidate_vfma_189", 13824⟩ rest
      parameter_bound (written_bound "candidate_vfma_189" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r326", "candidate_vto_copy_27", "candidate_vsub_27"⟩ rest
      (written_bound "candidate_vto_copy_27" (by decide +kernel)) (written_bound "candidate_vsub_27" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r327", "candidate_vsub_27", "candidate_vfma_190"⟩ rest
      (written_bound "candidate_vsub_27" (by decide +kernel)) (written_bound "candidate_vfma_190" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r328", "candidate_vto_copy_27", "candidate_vfma_191"⟩ rest
      (written_bound "candidate_vto_copy_27" (by decide +kernel)) (written_bound "candidate_vfma_191" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r329", "candidate_vfma_192"⟩ rest
      (written_bound "candidate_vfma_192" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r330", "candidate_vfma_191", "candidate_vfma_192", "candidate_vfma_193"⟩ rest
      (written_bound "candidate_vfma_191" (by decide +kernel)) (written_bound "candidate_vfma_192" (by decide +kernel)) (written_bound "candidate_vfma_193" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r331", "candidate_vfma_193", "candidate_vsqrt_27"⟩ rest
      (written_bound "candidate_vfma_193" (by decide +kernel)) (written_bound "candidate_vsqrt_27" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r332", "candidate_vsqrt_27", "candidate_vfma_194"⟩ rest
      (written_bound "candidate_vsqrt_27" (by decide +kernel)) (written_bound "candidate_vfma_194" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r333", "candidate_vfma_194", "candidate_vadd_27"⟩ rest
      (written_bound "candidate_vfma_194" (by decide +kernel)) (written_bound "candidate_vadd_27" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r334", "candidate_vfma_190", "candidate_vadd_27", "candidate_vdiv_27"⟩ rest
      (written_bound "candidate_vfma_190" (by decide +kernel)) (written_bound "candidate_vadd_27" (by decide +kernel)) (written_bound "candidate_vdiv_27" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r335", "candidate_vdiv_27", "candidate_vfma_189", "candidate_vfma_195"⟩ rest
      (written_bound "candidate_vdiv_27" (by decide +kernel)) (written_bound "candidate_vfma_189" (by decide +kernel)) (written_bound "candidate_vfma_195" (by decide +kernel)),
    CandidateRowStep0.plan ⟨"r336", "input0", "candidate_vto_copy_28", 14336⟩ rest
      gradient_bound (written_bound "candidate_vto_copy_28" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep1.plan ⟨"r337", "parameter0", "candidate_vfma_196", 14336⟩ rest
      parameter_bound (written_bound "candidate_vfma_196" (by decide +kernel)) (by decide +kernel),
    CandidateRowStep2.plan ⟨"r338", "candidate_vto_copy_28", "candidate_vsub_28"⟩ rest
      (written_bound "candidate_vto_copy_28" (by decide +kernel)) (written_bound "candidate_vsub_28" (by decide +kernel)),
    CandidateRowStep3.plan ⟨"r339", "candidate_vsub_28", "candidate_vfma_197"⟩ rest
      (written_bound "candidate_vsub_28" (by decide +kernel)) (written_bound "candidate_vfma_197" (by decide +kernel)),
    CandidateRowStep4.plan ⟨"r340", "candidate_vto_copy_28", "candidate_vfma_198"⟩ rest
      (written_bound "candidate_vto_copy_28" (by decide +kernel)) (written_bound "candidate_vfma_198" (by decide +kernel)),
    CandidateRowStep5.plan ⟨"r341", "candidate_vfma_199"⟩ rest
      (written_bound "candidate_vfma_199" (by decide +kernel)),
    CandidateRowStep6.plan ⟨"r342", "candidate_vfma_198", "candidate_vfma_199", "candidate_vfma_200"⟩ rest
      (written_bound "candidate_vfma_198" (by decide +kernel)) (written_bound "candidate_vfma_199" (by decide +kernel)) (written_bound "candidate_vfma_200" (by decide +kernel)),
    CandidateRowStep7.plan ⟨"r343", "candidate_vfma_200", "candidate_vsqrt_28"⟩ rest
      (written_bound "candidate_vfma_200" (by decide +kernel)) (written_bound "candidate_vsqrt_28" (by decide +kernel)),
    CandidateRowStep8.plan ⟨"r344", "candidate_vsqrt_28", "candidate_vfma_201"⟩ rest
      (written_bound "candidate_vsqrt_28" (by decide +kernel)) (written_bound "candidate_vfma_201" (by decide +kernel)),
    CandidateRowStep9.plan ⟨"r345", "candidate_vfma_201", "candidate_vadd_28"⟩ rest
      (written_bound "candidate_vfma_201" (by decide +kernel)) (written_bound "candidate_vadd_28" (by decide +kernel)),
    CandidateRowStep10.plan ⟨"r346", "candidate_vfma_197", "candidate_vadd_28", "candidate_vdiv_28"⟩ rest
      (written_bound "candidate_vfma_197" (by decide +kernel)) (written_bound "candidate_vadd_28" (by decide +kernel)) (written_bound "candidate_vdiv_28" (by decide +kernel)),
    CandidateRowStep11.plan ⟨"r347", "candidate_vdiv_28", "candidate_vfma_196", "candidate_vfma_202"⟩ rest
      (written_bound "candidate_vdiv_28" (by decide +kernel)) (written_bound "candidate_vfma_196" (by decide +kernel)) (written_bound "candidate_vfma_202" (by decide +kernel))
  ]

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

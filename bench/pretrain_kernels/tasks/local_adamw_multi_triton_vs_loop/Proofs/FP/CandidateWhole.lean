import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Transfer
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateHead
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateOutput
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows01
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows05
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows09
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows13
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows17
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows21
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows25
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateRows29

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
def candidateTail (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    candidateRows01 rest,
    candidateRows05 rest,
    candidateRows09 rest,
    candidateRows13 rest,
    candidateRows17 rest,
    candidateRows21 rest,
    candidateRows25 rest,
    candidateRows29 rest
  ]

theorem candidate_tail_frame (rest : Algebra Word) :
    ("candidate_vfma_6" : RegionName) ∉ (candidateTail rest).writes := by
  change ("candidate_vfma_6" : RegionName) ∉ ([
    "candidate_vto_copy_1", "candidate_vfma_7", "candidate_vsub_1", "candidate_vfma_8", "candidate_vfma_9", "candidate_vfma_10",
    "candidate_vfma_11", "candidate_vsqrt_1", "candidate_vfma_12", "candidate_vadd_1", "candidate_vdiv_1", "candidate_vfma_13",
    "candidate_vto_copy_2", "candidate_vfma_14", "candidate_vsub_2", "candidate_vfma_15", "candidate_vfma_16", "candidate_vfma_17",
    "candidate_vfma_18", "candidate_vsqrt_2", "candidate_vfma_19", "candidate_vadd_2", "candidate_vdiv_2", "candidate_vfma_20",
    "candidate_vto_copy_3", "candidate_vfma_21", "candidate_vsub_3", "candidate_vfma_22", "candidate_vfma_23", "candidate_vfma_24",
    "candidate_vfma_25", "candidate_vsqrt_3", "candidate_vfma_26", "candidate_vadd_3", "candidate_vdiv_3", "candidate_vfma_27",
    "candidate_vto_copy_4", "candidate_vfma_28", "candidate_vsub_4", "candidate_vfma_29", "candidate_vfma_30", "candidate_vfma_31",
    "candidate_vfma_32", "candidate_vsqrt_4", "candidate_vfma_33", "candidate_vadd_4", "candidate_vdiv_4", "candidate_vfma_34",
    "candidate_vto_copy_5", "candidate_vfma_35", "candidate_vsub_5", "candidate_vfma_36", "candidate_vfma_37", "candidate_vfma_38",
    "candidate_vfma_39", "candidate_vsqrt_5", "candidate_vfma_40", "candidate_vadd_5", "candidate_vdiv_5", "candidate_vfma_41",
    "candidate_vto_copy_6", "candidate_vfma_42", "candidate_vsub_6", "candidate_vfma_43", "candidate_vfma_44", "candidate_vfma_45",
    "candidate_vfma_46", "candidate_vsqrt_6", "candidate_vfma_47", "candidate_vadd_6", "candidate_vdiv_6", "candidate_vfma_48",
    "candidate_vto_copy_7", "candidate_vfma_49", "candidate_vsub_7", "candidate_vfma_50", "candidate_vfma_51", "candidate_vfma_52",
    "candidate_vfma_53", "candidate_vsqrt_7", "candidate_vfma_54", "candidate_vadd_7", "candidate_vdiv_7", "candidate_vfma_55",
    "candidate_vto_copy_8", "candidate_vfma_56", "candidate_vsub_8", "candidate_vfma_57", "candidate_vfma_58", "candidate_vfma_59",
    "candidate_vfma_60", "candidate_vsqrt_8", "candidate_vfma_61", "candidate_vadd_8", "candidate_vdiv_8", "candidate_vfma_62",
    "candidate_vto_copy_9", "candidate_vfma_63", "candidate_vsub_9", "candidate_vfma_64", "candidate_vfma_65", "candidate_vfma_66",
    "candidate_vfma_67", "candidate_vsqrt_9", "candidate_vfma_68", "candidate_vadd_9", "candidate_vdiv_9", "candidate_vfma_69",
    "candidate_vto_copy_10", "candidate_vfma_70", "candidate_vsub_10", "candidate_vfma_71", "candidate_vfma_72", "candidate_vfma_73",
    "candidate_vfma_74", "candidate_vsqrt_10", "candidate_vfma_75", "candidate_vadd_10", "candidate_vdiv_10", "candidate_vfma_76",
    "candidate_vto_copy_11", "candidate_vfma_77", "candidate_vsub_11", "candidate_vfma_78", "candidate_vfma_79", "candidate_vfma_80",
    "candidate_vfma_81", "candidate_vsqrt_11", "candidate_vfma_82", "candidate_vadd_11", "candidate_vdiv_11", "candidate_vfma_83",
    "candidate_vto_copy_12", "candidate_vfma_84", "candidate_vsub_12", "candidate_vfma_85", "candidate_vfma_86", "candidate_vfma_87",
    "candidate_vfma_88", "candidate_vsqrt_12", "candidate_vfma_89", "candidate_vadd_12", "candidate_vdiv_12", "candidate_vfma_90",
    "candidate_vto_copy_13", "candidate_vfma_91", "candidate_vsub_13", "candidate_vfma_92", "candidate_vfma_93", "candidate_vfma_94",
    "candidate_vfma_95", "candidate_vsqrt_13", "candidate_vfma_96", "candidate_vadd_13", "candidate_vdiv_13", "candidate_vfma_97",
    "candidate_vto_copy_14", "candidate_vfma_98", "candidate_vsub_14", "candidate_vfma_99", "candidate_vfma_100", "candidate_vfma_101",
    "candidate_vfma_102", "candidate_vsqrt_14", "candidate_vfma_103", "candidate_vadd_14", "candidate_vdiv_14", "candidate_vfma_104",
    "candidate_vto_copy_15", "candidate_vfma_105", "candidate_vsub_15", "candidate_vfma_106", "candidate_vfma_107", "candidate_vfma_108",
    "candidate_vfma_109", "candidate_vsqrt_15", "candidate_vfma_110", "candidate_vadd_15", "candidate_vdiv_15", "candidate_vfma_111",
    "candidate_vto_copy_16", "candidate_vfma_112", "candidate_vsub_16", "candidate_vfma_113", "candidate_vfma_114", "candidate_vfma_115",
    "candidate_vfma_116", "candidate_vsqrt_16", "candidate_vfma_117", "candidate_vadd_16", "candidate_vdiv_16", "candidate_vfma_118",
    "candidate_vto_copy_17", "candidate_vfma_119", "candidate_vsub_17", "candidate_vfma_120", "candidate_vfma_121", "candidate_vfma_122",
    "candidate_vfma_123", "candidate_vsqrt_17", "candidate_vfma_124", "candidate_vadd_17", "candidate_vdiv_17", "candidate_vfma_125",
    "candidate_vto_copy_18", "candidate_vfma_126", "candidate_vsub_18", "candidate_vfma_127", "candidate_vfma_128", "candidate_vfma_129",
    "candidate_vfma_130", "candidate_vsqrt_18", "candidate_vfma_131", "candidate_vadd_18", "candidate_vdiv_18", "candidate_vfma_132",
    "candidate_vto_copy_19", "candidate_vfma_133", "candidate_vsub_19", "candidate_vfma_134", "candidate_vfma_135", "candidate_vfma_136",
    "candidate_vfma_137", "candidate_vsqrt_19", "candidate_vfma_138", "candidate_vadd_19", "candidate_vdiv_19", "candidate_vfma_139",
    "candidate_vto_copy_20", "candidate_vfma_140", "candidate_vsub_20", "candidate_vfma_141", "candidate_vfma_142", "candidate_vfma_143",
    "candidate_vfma_144", "candidate_vsqrt_20", "candidate_vfma_145", "candidate_vadd_20", "candidate_vdiv_20", "candidate_vfma_146",
    "candidate_vto_copy_21", "candidate_vfma_147", "candidate_vsub_21", "candidate_vfma_148", "candidate_vfma_149", "candidate_vfma_150",
    "candidate_vfma_151", "candidate_vsqrt_21", "candidate_vfma_152", "candidate_vadd_21", "candidate_vdiv_21", "candidate_vfma_153",
    "candidate_vto_copy_22", "candidate_vfma_154", "candidate_vsub_22", "candidate_vfma_155", "candidate_vfma_156", "candidate_vfma_157",
    "candidate_vfma_158", "candidate_vsqrt_22", "candidate_vfma_159", "candidate_vadd_22", "candidate_vdiv_22", "candidate_vfma_160",
    "candidate_vto_copy_23", "candidate_vfma_161", "candidate_vsub_23", "candidate_vfma_162", "candidate_vfma_163", "candidate_vfma_164",
    "candidate_vfma_165", "candidate_vsqrt_23", "candidate_vfma_166", "candidate_vadd_23", "candidate_vdiv_23", "candidate_vfma_167",
    "candidate_vto_copy_24", "candidate_vfma_168", "candidate_vsub_24", "candidate_vfma_169", "candidate_vfma_170", "candidate_vfma_171",
    "candidate_vfma_172", "candidate_vsqrt_24", "candidate_vfma_173", "candidate_vadd_24", "candidate_vdiv_24", "candidate_vfma_174",
    "candidate_vto_copy_25", "candidate_vfma_175", "candidate_vsub_25", "candidate_vfma_176", "candidate_vfma_177", "candidate_vfma_178",
    "candidate_vfma_179", "candidate_vsqrt_25", "candidate_vfma_180", "candidate_vadd_25", "candidate_vdiv_25", "candidate_vfma_181",
    "candidate_vto_copy_26", "candidate_vfma_182", "candidate_vsub_26", "candidate_vfma_183", "candidate_vfma_184", "candidate_vfma_185",
    "candidate_vfma_186", "candidate_vsqrt_26", "candidate_vfma_187", "candidate_vadd_26", "candidate_vdiv_26", "candidate_vfma_188",
    "candidate_vto_copy_27", "candidate_vfma_189", "candidate_vsub_27", "candidate_vfma_190", "candidate_vfma_191", "candidate_vfma_192",
    "candidate_vfma_193", "candidate_vsqrt_27", "candidate_vfma_194", "candidate_vadd_27", "candidate_vdiv_27", "candidate_vfma_195",
    "candidate_vto_copy_28", "candidate_vfma_196", "candidate_vsub_28", "candidate_vfma_197", "candidate_vfma_198", "candidate_vfma_199",
    "candidate_vfma_200", "candidate_vsqrt_28", "candidate_vfma_201", "candidate_vadd_28", "candidate_vdiv_28", "candidate_vfma_202",
    "candidate_vto_copy_29", "candidate_vfma_203", "candidate_vsub_29", "candidate_vfma_204", "candidate_vfma_205", "candidate_vfma_206",
    "candidate_vfma_207", "candidate_vsqrt_29", "candidate_vfma_208", "candidate_vadd_29", "candidate_vdiv_29", "candidate_vfma_209",
    "candidate_vto_copy_30", "candidate_vfma_210", "candidate_vsub_30", "candidate_vfma_211", "candidate_vfma_212", "candidate_vfma_213",
    "candidate_vfma_214", "candidate_vsqrt_30", "candidate_vfma_215", "candidate_vadd_30", "candidate_vdiv_30", "candidate_vfma_216",
    "candidate_vto_copy_31", "candidate_vfma_217", "candidate_vsub_31", "candidate_vfma_218", "candidate_vfma_219", "candidate_vfma_220",
    "candidate_vfma_221", "candidate_vsqrt_31", "candidate_vfma_222", "candidate_vadd_31", "candidate_vdiv_31", "candidate_vfma_223"
  ] : List RegionName)
  decide +kernel

def candidatePlan (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [candidateHead rest,candidateTail rest,candidate384Plan rest,candidate385Plan rest]

theorem candidate_source (rest : Algebra Word) :
    Kernels.candidate.surfaceBody=(candidatePlan rest).body := rfl

attribute [local irreducible] candidate384Execution candidate385Execution in
theorem candidate_whole (rest : Algebra Word) (s : State Word)
    (hp : s.mem "parameter0" 0=Cell.mk .real negZero)
    (hx : s.mem "input0" 0=Cell.mk .bf16 posZero) :
    ∃ t, run (model rest) Kernels.candidate.surfaceBody s=some t ∧
      Safety.traceSafeList (model rest) bounds Kernels.candidate.surfaceBody s ∧
      t.mem "out" 0=Cell.mk .real posZero := by
  refine Plan.compose (candidateHead rest) (candidateTail rest)
    (candidate384Plan rest) (candidate385Plan rest)
    Kernels.candidate.surfaceBody (candidate_source rest) s
    (fun state => state.mem "candidate_vfma_6" 0 = Cell.mk .real posZero)
    (fun state => state.mem "candidate_vstack" 0 = Cell.mk .real posZero)
    (fun state => state.mem "out" 0 = Cell.mk .real posZero) ?_ ?_ ?_ ?_
  · exact candidate_head_word rest s hp hx
  · intro a observed
    exact (((candidateTail rest).execute a).frame "candidate_vfma_6" 0 (candidate_tail_frame rest)).trans observed
  · intro a observed
    exact candidate_gather_word rest a observed
  · intro a observed
    exact candidate_output_word rest a observed


#axiomsClean candidate_source
#axiomsClean candidate_whole

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

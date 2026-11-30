import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_dx.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.LinearMemoryBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_dx.FPWitness

open VeriTile Triton FP.Structural

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def scratchRegions : List RegionName :=
  ["vmul", "vmul_1", "vadd", "vmul_2", "vmul_3", "vmul_4", "vadd_1", "vmul_5", "vmul_6",
  "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6", "vcat", "vadd_2",
  "vto_copy_14", "vdiv", "vpow_1", "vreciprocal", "vmul_7", "vto_copy_16", "vbmm", "vcat_1", "vcos",
  "vmul_9", "vsin", "vmul_10", "vto_copy_17", "vto_copy_18", "vsub", "vcat_3", "vsub_1", "vne",
  "vcumsum_1", "veq", "vtril", "vbitwise_and", "vwhere", "vmm", "vto_copy_20", "vpow_3", "vmean",
  "vadd_3", "vrsqrt", "vmul_13", "vmul_14", "vto_copy_21", "vmm_1", "vmm_2", "vto_copy_22", "vpow_4",
  "vmean_1", "vadd_4", "vrsqrt_1", "vmul_15", "vmul_16", "vto_copy_23", "vmm_3", "vmul_17", "vmul_18",
  "vsub_9", "vmul_19", "vmul_20", "vadd_5", "vcat_5", "vmul_21", "vmul_22", "vsub_10", "vmul_23",
  "vmul_24", "vadd_6", "vcat_6", "vcat_7", "vcat_8", "vbmm_2", "vmul_25", "vadd_7", "vto_copy_24",
  "vsoftmax", "vto_copy_25", "vmm_5", "vbmm_4", "vbmm_5", "vto_copy_26", "vsoftmax_backward_data", "vto_copy_27", "vmul_26",
  "vbmm_6", "vbmm_7", "vsum_1", "vmul_27", "vmul_28", "vneg", "vmul_29", "vadd_8", "vmul_30",
  "vadd_9", "vmul_31", "vmul_32", "vneg_1", "vmul_33", "vadd_10", "vmul_34", "vadd_11", "vslice_backward",
  "vslice_backward_1", "vadd_12", "vslice_backward_2", "vslice_backward_3", "vadd_13", "vcat_9", "vcat_10", "vmm_6", "vto_copy_28",
  "vmul_35", "vmul_36", "vmul_37", "vsum_2", "vpow_5", "vmul_38", "vmul_39", "vdiv_2", "vpow_6",
  "vmul_40", "vmul_41", "vadd_14", "vto_copy_29", "vcat_11", "vmm_7", "vmm_8", "vto_copy_30", "vmul_42",
  "vmul_43", "vmul_44", "vsum_3", "vpow_7", "vmul_45", "vmul_46", "vdiv_3", "vpow_8", "vmul_47",
  "vmul_48", "vadd_15", "vto_copy_31", "vmm_9", "vadd_16", "candidate_vmul", "candidate_vmul_1", "candidate_vadd", "candidate_vmul_2",
  "candidate_vmul_3", "candidate_vmul_4", "candidate_vadd_1", "candidate_vmul_5", "candidate_vmul_6", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_3",
  "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6", "candidate_vcat", "candidate_vadd_2", "candidate_vsort_value", "candidate_vsort_index", "candidate_vindex", "candidate_vsub_8",
  "candidate_vindex_1", "candidate_vmm", "candidate_vto_copy_20", "candidate_vpow_3", "candidate_vmean", "candidate_vadd_3", "candidate_vrsqrt", "candidate_vmul_13", "candidate_vmul_14",
  "candidate_vto_copy_21", "candidate_vmm_1", "candidate_vmm_2", "candidate_vto_copy_22", "candidate_vpow_4", "candidate_vmean_1", "candidate_vadd_4", "candidate_vrsqrt_1", "candidate_vmul_15",
  "candidate_vmul_16", "candidate_vto_copy_23", "candidate_vdiv_2", "candidate_vpow_5", "candidate_vreciprocal_2", "candidate_vmul_17", "candidate_vto_copy_24", "candidate_vadd_5", "candidate_vmul_18",
  "candidate_vcos_2", "candidate_vto_copy_25", "candidate_vsin_2", "candidate_vto_copy_26", "candidate_vneg", "candidate_vstack", "candidate_vmul_19", "candidate_vmul_20", "candidate_vadd_6",
  "candidate_vcos_3", "candidate_vto_copy_27", "candidate_vsin_3", "candidate_vto_copy_28", "candidate_vneg_1", "candidate_vstack_1", "candidate_vmul_21", "candidate_vmul_22", "candidate_vadd_7",
  "candidate_vcat_5", "candidate_vindex_2", "candidate_vbmm_2", "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vbmm_3", "candidate_vto_copy_31", "candidate_vto_copy_32", "candidate_vmm_3",
  "candidate_vadd_8", "candidate_vmul_23", "candidate_vadd_9", "candidate_vsub_9", "candidate_vgt", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vto_copy_33", "candidate_vmm_4",
  "candidate_vlogsumexp", "candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vbmm_4", "candidate_vto_copy_36", "candidate_vto_copy_37", "candidate_vmm_5", "candidate_vadd_10", "candidate_vmul_24",
  "candidate_vadd_11", "candidate_vsub_10", "candidate_vgt_1", "candidate_vmasked_fill_1", "candidate_vsoftmax_1", "candidate_vto_copy_38", "candidate_vmm_6", "candidate_vlogsumexp_1", "candidate_vto_copy_39",
  "candidate_vto_copy_40", "candidate_vbmm_5", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vmm_7", "candidate_vadd_12", "candidate_vmul_25", "candidate_vadd_13", "candidate_vsub_11",
  "candidate_vgt_2", "candidate_vmasked_fill_2", "candidate_vsoftmax_2", "candidate_vto_copy_43", "candidate_vmm_8", "candidate_vlogsumexp_2", "candidate_vcat_6", "candidate_vcat_7", "candidate_vbmm_6",
  "candidate_vbmm_7", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vbmm_8", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vmm_9", "candidate_vadd_14", "candidate_vmul_26",
  "candidate_vadd_15", "candidate_vsub_12", "candidate_vgt_3", "candidate_vmasked_fill_3", "candidate_vsoftmax_3", "candidate_vto_copy_48", "candidate_vmm_10", "candidate_vlogsumexp_3", "candidate_vto_copy_49",
  "candidate_vto_copy_50", "candidate_vbmm_9", "candidate_vto_copy_51", "candidate_vto_copy_52", "candidate_vmm_11", "candidate_vadd_16", "candidate_vmul_27", "candidate_vadd_17", "candidate_vsub_13",
  "candidate_vgt_4", "candidate_vmasked_fill_4", "candidate_vsoftmax_4", "candidate_vto_copy_53", "candidate_vmm_12", "candidate_vlogsumexp_4", "candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vbmm_10",
  "candidate_vto_copy_56", "candidate_vto_copy_57", "candidate_vmm_13", "candidate_vadd_18", "candidate_vmul_28", "candidate_vadd_19", "candidate_vsub_14", "candidate_vgt_5", "candidate_vmasked_fill_5",
  "candidate_vsoftmax_5", "candidate_vto_copy_58", "candidate_vmm_14", "candidate_vlogsumexp_5", "candidate_vcat_8", "candidate_vcat_9", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vto_copy_59",
  "candidate_vto_copy_60", "candidate_vbmm_13", "candidate_vto_copy_61", "candidate_vto_copy_62", "candidate_vmm_15", "candidate_vadd_20", "candidate_vmul_29", "candidate_vadd_21", "candidate_vsub_15",
  "candidate_vgt_6", "candidate_vmasked_fill_6", "candidate_vsoftmax_6", "candidate_vto_copy_63", "candidate_vmm_16", "candidate_vlogsumexp_6", "candidate_vto_copy_64", "candidate_vto_copy_65", "candidate_vbmm_14",
  "candidate_vto_copy_66", "candidate_vto_copy_67", "candidate_vmm_17", "candidate_vadd_22", "candidate_vmul_30", "candidate_vadd_23", "candidate_vsub_16", "candidate_vgt_7", "candidate_vmasked_fill_7",
  "candidate_vsoftmax_7", "candidate_vto_copy_68", "candidate_vmm_18", "candidate_vlogsumexp_7", "candidate_vto_copy_69", "candidate_vto_copy_70", "candidate_vbmm_15", "candidate_vto_copy_71", "candidate_vto_copy_72",
  "candidate_vmm_19", "candidate_vadd_24", "candidate_vmul_31", "candidate_vadd_25", "candidate_vsub_17", "candidate_vgt_8", "candidate_vmasked_fill_8", "candidate_vsoftmax_8", "candidate_vto_copy_73",
  "candidate_vmm_20", "candidate_vlogsumexp_8", "candidate_vcat_10", "candidate_vcat_11", "candidate_vbmm_16", "candidate_vbmm_17", "candidate_vto_copy_74", "candidate_vto_copy_75", "candidate_vbmm_18",
  "candidate_vto_copy_76", "candidate_vto_copy_77", "candidate_vmm_21", "candidate_vadd_26", "candidate_vmul_32", "candidate_vadd_27", "candidate_vsub_18", "candidate_vgt_9", "candidate_vmasked_fill_9",
  "candidate_vsoftmax_9", "candidate_vto_copy_78", "candidate_vmm_22", "candidate_vlogsumexp_9", "candidate_vto_copy_79", "candidate_vto_copy_80", "candidate_vbmm_19", "candidate_vto_copy_81", "candidate_vto_copy_82",
  "candidate_vmm_23", "candidate_vadd_28", "candidate_vmul_33", "candidate_vadd_29", "candidate_vsub_19", "candidate_vgt_10", "candidate_vmasked_fill_10", "candidate_vsoftmax_10", "candidate_vto_copy_83",
  "candidate_vmm_24", "candidate_vlogsumexp_10", "candidate_vto_copy_84", "candidate_vto_copy_85", "candidate_vbmm_20", "candidate_vto_copy_86", "candidate_vto_copy_87", "candidate_vmm_25", "candidate_vadd_30",
  "candidate_vmul_34", "candidate_vadd_31", "candidate_vsub_20", "candidate_vgt_11", "candidate_vmasked_fill_11", "candidate_vsoftmax_11", "candidate_vto_copy_88", "candidate_vmm_26", "candidate_vlogsumexp_11",
  "candidate_vcat_12", "candidate_vcat_13", "candidate_vbmm_21", "candidate_vindex_put", "candidate_vmm_28", "candidate_vbmm_22", "candidate_vbmm_23", "candidate_vcat_15", "candidate_vcat_16",
  "candidate_vto_copy_89", "candidate_vto_copy_90", "candidate_vto_copy_91", "candidate_vto_copy_92", "candidate_vto_copy_93", "candidate_vbmm_24", "candidate_vmul_35", "candidate_vadd_32", "candidate_vsub_21",
  "candidate_vgt_12", "candidate_vmasked_fill_12", "candidate_vsub_22", "candidate_vexp", "candidate_vmul_36", "candidate_vsum_1", "candidate_vbmm_25", "candidate_vsub_23", "candidate_vmul_37",
  "candidate_vbmm_26", "candidate_vmul_38", "candidate_vto_copy_94", "candidate_vbmm_27", "candidate_vmul_39", "candidate_vto_copy_95", "candidate_vbmm_28", "candidate_vto_copy_96", "candidate_vcat_17",
  "candidate_vcat_18", "candidate_vto_copy_97", "candidate_vto_copy_98", "candidate_vto_copy_99", "candidate_vto_copy_100", "candidate_vto_copy_101", "candidate_vbmm_29", "candidate_vmul_40", "candidate_vadd_33",
  "candidate_vsub_24", "candidate_vgt_13", "candidate_vmasked_fill_13", "candidate_vsub_25", "candidate_vexp_1", "candidate_vmul_41", "candidate_vsum_2", "candidate_vbmm_30", "candidate_vsub_26",
  "candidate_vmul_42", "candidate_vbmm_31", "candidate_vmul_43", "candidate_vto_copy_102", "candidate_vbmm_32", "candidate_vmul_44", "candidate_vto_copy_103", "candidate_vbmm_33", "candidate_vto_copy_104",
  "candidate_vcat_19", "candidate_vcat_20", "candidate_vto_copy_105", "candidate_vto_copy_106", "candidate_vto_copy_107", "candidate_vto_copy_108", "candidate_vto_copy_109", "candidate_vbmm_34", "candidate_vmul_45",
  "candidate_vadd_34", "candidate_vsub_27", "candidate_vgt_14", "candidate_vmasked_fill_14", "candidate_vsub_28", "candidate_vexp_2", "candidate_vmul_46", "candidate_vsum_3", "candidate_vbmm_35",
  "candidate_vsub_29", "candidate_vmul_47", "candidate_vbmm_36", "candidate_vmul_48", "candidate_vto_copy_110", "candidate_vbmm_37", "candidate_vmul_49", "candidate_vto_copy_111", "candidate_vbmm_38",
  "candidate_vto_copy_112", "candidate_vcat_21", "candidate_vcat_22", "candidate_vcat_23", "candidate_vcat_24", "candidate_vcat_25", "candidate_vsum_4", "candidate_vbmm_39", "candidate_vbmm_40",
  "candidate_vadd_35", "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vbmm_43", "candidate_vbmm_44", "candidate_vcat_27", "candidate_vcat_28",
  "candidate_vto_copy_113", "candidate_vto_copy_114", "candidate_vto_copy_115", "candidate_vto_copy_116", "candidate_vto_copy_117", "candidate_vbmm_45", "candidate_vmul_50", "candidate_vadd_36", "candidate_vsub_30",
  "candidate_vgt_15", "candidate_vmasked_fill_15", "candidate_vsub_31", "candidate_vexp_3", "candidate_vmul_51", "candidate_vsum_5", "candidate_vbmm_46", "candidate_vsub_32", "candidate_vmul_52",
  "candidate_vbmm_47", "candidate_vmul_53", "candidate_vto_copy_118", "candidate_vbmm_48", "candidate_vmul_54", "candidate_vto_copy_119", "candidate_vbmm_49", "candidate_vto_copy_120", "candidate_vcat_29",
  "candidate_vcat_30", "candidate_vto_copy_121", "candidate_vto_copy_122", "candidate_vto_copy_123", "candidate_vto_copy_124", "candidate_vto_copy_125", "candidate_vbmm_50", "candidate_vmul_55", "candidate_vadd_37",
  "candidate_vsub_33", "candidate_vgt_16", "candidate_vmasked_fill_16", "candidate_vsub_34", "candidate_vexp_4", "candidate_vmul_56", "candidate_vsum_6", "candidate_vbmm_51", "candidate_vsub_35",
  "candidate_vmul_57", "candidate_vbmm_52", "candidate_vmul_58", "candidate_vto_copy_126", "candidate_vbmm_53", "candidate_vmul_59", "candidate_vto_copy_127", "candidate_vbmm_54", "candidate_vto_copy_128",
  "candidate_vcat_31", "candidate_vcat_32", "candidate_vto_copy_129", "candidate_vto_copy_130", "candidate_vto_copy_131", "candidate_vto_copy_132", "candidate_vto_copy_133", "candidate_vbmm_55", "candidate_vmul_60",
  "candidate_vadd_38", "candidate_vsub_36", "candidate_vgt_17", "candidate_vmasked_fill_17", "candidate_vsub_37", "candidate_vexp_5", "candidate_vmul_61", "candidate_vsum_7", "candidate_vbmm_56",
  "candidate_vsub_38", "candidate_vmul_62", "candidate_vbmm_57", "candidate_vmul_63", "candidate_vto_copy_134", "candidate_vbmm_58", "candidate_vmul_64", "candidate_vto_copy_135", "candidate_vbmm_59",
  "candidate_vto_copy_136", "candidate_vcat_33", "candidate_vcat_34", "candidate_vcat_35", "candidate_vcat_36", "candidate_vcat_37", "candidate_vsum_8", "candidate_vbmm_60", "candidate_vbmm_61",
  "candidate_vadd_39", "candidate_vslice_backward_4", "candidate_vadd_40", "candidate_vslice_backward_5", "candidate_vadd_41", "candidate_vslice_backward_6", "candidate_vadd_42", "candidate_vslice_backward_7", "candidate_vadd_43",
  "candidate_vbmm_64", "candidate_vbmm_65", "candidate_vcat_39", "candidate_vcat_40", "candidate_vto_copy_137", "candidate_vto_copy_138", "candidate_vto_copy_139", "candidate_vto_copy_140", "candidate_vto_copy_141",
  "candidate_vbmm_66", "candidate_vmul_65", "candidate_vadd_44", "candidate_vsub_39", "candidate_vgt_18", "candidate_vmasked_fill_18", "candidate_vsub_40", "candidate_vexp_6", "candidate_vmul_66",
  "candidate_vsum_9", "candidate_vbmm_67", "candidate_vsub_41", "candidate_vmul_67", "candidate_vbmm_68", "candidate_vmul_68", "candidate_vto_copy_142", "candidate_vbmm_69", "candidate_vmul_69",
  "candidate_vto_copy_143", "candidate_vbmm_70", "candidate_vto_copy_144", "candidate_vto_copy_145", "candidate_vto_copy_146", "candidate_vto_copy_147", "candidate_vto_copy_148", "candidate_vto_copy_149", "candidate_vbmm_71",
  "candidate_vmul_70", "candidate_vadd_45", "candidate_vsub_42", "candidate_vgt_19", "candidate_vmasked_fill_19", "candidate_vsub_43", "candidate_vexp_7", "candidate_vmul_71", "candidate_vsum_10",
  "candidate_vbmm_72", "candidate_vsub_44", "candidate_vmul_72", "candidate_vbmm_73", "candidate_vmul_73", "candidate_vto_copy_150", "candidate_vbmm_74", "candidate_vmul_74", "candidate_vto_copy_151",
  "candidate_vbmm_75", "candidate_vto_copy_152", "candidate_vto_copy_153", "candidate_vto_copy_154", "candidate_vto_copy_155", "candidate_vto_copy_156", "candidate_vto_copy_157", "candidate_vbmm_76", "candidate_vmul_75",
  "candidate_vadd_46", "candidate_vsub_45", "candidate_vgt_20", "candidate_vmasked_fill_20", "candidate_vsub_46", "candidate_vexp_8", "candidate_vmul_76", "candidate_vsum_11", "candidate_vbmm_77",
  "candidate_vsub_47", "candidate_vmul_77", "candidate_vbmm_78", "candidate_vmul_78", "candidate_vto_copy_158", "candidate_vbmm_79", "candidate_vmul_79", "candidate_vto_copy_159", "candidate_vbmm_80",
  "candidate_vto_copy_160", "candidate_vcat_41", "candidate_vcat_42", "candidate_vcat_43", "candidate_vsum_12", "candidate_vbmm_81", "candidate_vbmm_82", "candidate_vadd_47", "candidate_vslice_backward_8",
  "candidate_vadd_48", "candidate_vslice_backward_9", "candidate_vadd_49", "candidate_vslice_backward_10", "candidate_vadd_50", "candidate_vslice_backward_11", "candidate_vadd_51", "candidate_vbmm_85", "candidate_vbmm_86",
  "candidate_vcat_45", "candidate_vcat_46", "candidate_vto_copy_161", "candidate_vto_copy_162", "candidate_vto_copy_163", "candidate_vto_copy_164", "candidate_vto_copy_165", "candidate_vbmm_87", "candidate_vmul_80",
  "candidate_vadd_52", "candidate_vsub_48", "candidate_vgt_21", "candidate_vmasked_fill_21", "candidate_vsub_49", "candidate_vexp_9", "candidate_vmul_81", "candidate_vsum_13", "candidate_vbmm_88",
  "candidate_vsub_50", "candidate_vmul_82", "candidate_vbmm_89", "candidate_vmul_83", "candidate_vto_copy_166", "candidate_vbmm_90", "candidate_vmul_84", "candidate_vto_copy_167", "candidate_vbmm_91",
  "candidate_vto_copy_168", "candidate_vcat_47", "candidate_vcat_48", "candidate_vto_copy_169", "candidate_vto_copy_170", "candidate_vto_copy_171", "candidate_vto_copy_172", "candidate_vto_copy_173", "candidate_vbmm_92",
  "candidate_vmul_85", "candidate_vadd_53", "candidate_vsub_51", "candidate_vgt_22", "candidate_vmasked_fill_22", "candidate_vsub_52", "candidate_vexp_10", "candidate_vmul_86", "candidate_vsum_14",
  "candidate_vbmm_93", "candidate_vsub_53", "candidate_vmul_87", "candidate_vbmm_94", "candidate_vmul_88", "candidate_vto_copy_174", "candidate_vbmm_95", "candidate_vmul_89", "candidate_vto_copy_175",
  "candidate_vbmm_96", "candidate_vto_copy_176", "candidate_vcat_49", "candidate_vcat_50", "candidate_vto_copy_177", "candidate_vto_copy_178", "candidate_vto_copy_179", "candidate_vto_copy_180", "candidate_vto_copy_181",
  "candidate_vbmm_97", "candidate_vmul_90", "candidate_vadd_54", "candidate_vsub_54", "candidate_vgt_23", "candidate_vmasked_fill_23", "candidate_vsub_55", "candidate_vexp_11", "candidate_vmul_91",
  "candidate_vsum_15", "candidate_vbmm_98", "candidate_vsub_56", "candidate_vmul_92", "candidate_vbmm_99", "candidate_vmul_93", "candidate_vto_copy_182", "candidate_vbmm_100", "candidate_vmul_94",
  "candidate_vto_copy_183", "candidate_vbmm_101", "candidate_vto_copy_184", "candidate_vcat_51", "candidate_vcat_52", "candidate_vcat_53", "candidate_vcat_54", "candidate_vcat_55", "candidate_vsum_16",
  "candidate_vbmm_102", "candidate_vbmm_103", "candidate_vadd_55", "candidate_vslice_backward_12", "candidate_vadd_56", "candidate_vslice_backward_13", "candidate_vadd_57", "candidate_vslice_backward_14", "candidate_vadd_58",
  "candidate_vslice_backward_15", "candidate_vadd_59", "candidate_vcat_57", "candidate_vindex_put_1", "candidate_vmul_95", "candidate_vmul_96", "candidate_vselect_backward", "candidate_vneg_2", "candidate_vselect_backward_1",
  "candidate_vadd_60", "candidate_vadd_61", "candidate_vmul_97", "candidate_vmul_98", "candidate_vselect_backward_2", "candidate_vneg_3", "candidate_vselect_backward_3", "candidate_vadd_62", "candidate_vadd_63",
  "candidate_vcat_58", "candidate_vto_copy_185", "candidate_vmul_99", "candidate_vmul_100", "candidate_vmul_101", "candidate_vsum_17", "candidate_vpow_6", "candidate_vmul_102", "candidate_vmul_103",
  "candidate_vdiv_3", "candidate_vpow_7", "candidate_vmul_104", "candidate_vmul_105", "candidate_vadd_64", "candidate_vto_copy_186", "candidate_vcat_59", "candidate_vmm_29", "candidate_vmm_30",
  "candidate_vto_copy_187", "candidate_vmul_106", "candidate_vmul_107", "candidate_vmul_108", "candidate_vsum_18", "candidate_vpow_8", "candidate_vmul_109", "candidate_vmul_110", "candidate_vdiv_4",
  "candidate_vpow_9", "candidate_vmul_111", "candidate_vmul_112", "candidate_vadd_65", "candidate_vto_copy_188", "candidate_vmm_31", "candidate_vadd_66", "candidate_vindex_put_2"]

private theorem scratchMap :
    IO.core.sbuf = ProgramIO.regionsFromList scratchRegions := rfl

theorem declared_ports (α : Type) :
    (ProgramIO.linearPorts (IO.FP.io α)).map IOChannel.buf = (IO.FP.io α).buffers := by
  simp only [ProgramIO.linearPorts, IO.FP.io, List.map_append, List.map_ofFn]
  change List.ofFn IO.core.ibuf ++ (List.ofFn IO.core.obuf ++ List.ofFn IO.core.sbuf) = IO.core.bufs
  have lists := congrArg (fun f : Fin IO.core.nScr → RegionName => List.ofFn f) scratchMap
  have scratchEq : List.ofFn IO.core.sbuf = scratchRegions :=
    lists.trans (ProgramIO.ofFn_regionsFromList scratchRegions)
  have allocation :
      List.ofFn IO.core.ibuf ++ (List.ofFn IO.core.obuf ++ scratchRegions) = IO.core.bufs := rfl
  exact (congrArg (fun scratch => List.ofFn IO.core.ibuf ++ (List.ofFn IO.core.obuf ++ scratch))
    scratchEq).trans allocation

#axiomsClean declared_ports

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_dx.FPWitness

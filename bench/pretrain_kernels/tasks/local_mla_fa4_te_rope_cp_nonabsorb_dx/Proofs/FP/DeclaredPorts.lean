import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_dx.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.LinearMemoryBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_dx.FPWitness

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
  "candidate_vcat_5", "candidate_vindex_2", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vcat_6", "candidate_vcat_7", "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vbmm_4",
  "candidate_vmul_23", "candidate_vadd_8", "candidate_vsub_9", "candidate_vgt", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vto_copy_31", "candidate_vto_copy_32", "candidate_vto_copy_33",
  "candidate_vbmm_6", "candidate_vmul_24", "candidate_vadd_9", "candidate_vsub_10", "candidate_vgt_1", "candidate_vmasked_fill_1", "candidate_vsoftmax_1", "candidate_vto_copy_34", "candidate_vto_copy_35",
  "candidate_vto_copy_36", "candidate_vbmm_8", "candidate_vmul_25", "candidate_vadd_10", "candidate_vsub_11", "candidate_vgt_2", "candidate_vmasked_fill_2", "candidate_vsoftmax_2", "candidate_vto_copy_37",
  "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vcat_9", "candidate_vcat_10", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vbmm_12", "candidate_vmul_26", "candidate_vadd_11",
  "candidate_vsub_12", "candidate_vgt_3", "candidate_vmasked_fill_3", "candidate_vsoftmax_3", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vbmm_14", "candidate_vmul_27",
  "candidate_vadd_12", "candidate_vsub_13", "candidate_vgt_4", "candidate_vmasked_fill_4", "candidate_vsoftmax_4", "candidate_vto_copy_43", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vbmm_16",
  "candidate_vmul_28", "candidate_vadd_13", "candidate_vsub_14", "candidate_vgt_5", "candidate_vmasked_fill_5", "candidate_vsoftmax_5", "candidate_vto_copy_46", "candidate_vbmm_18", "candidate_vbmm_19",
  "candidate_vcat_12", "candidate_vcat_13", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vbmm_20", "candidate_vmul_29", "candidate_vadd_14", "candidate_vsub_15", "candidate_vgt_6",
  "candidate_vmasked_fill_6", "candidate_vsoftmax_6", "candidate_vto_copy_49", "candidate_vto_copy_50", "candidate_vto_copy_51", "candidate_vbmm_22", "candidate_vmul_30", "candidate_vadd_15", "candidate_vsub_16",
  "candidate_vgt_7", "candidate_vmasked_fill_7", "candidate_vsoftmax_7", "candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vbmm_24", "candidate_vmul_31", "candidate_vadd_16",
  "candidate_vsub_17", "candidate_vgt_8", "candidate_vmasked_fill_8", "candidate_vsoftmax_8", "candidate_vto_copy_55", "candidate_vbmm_26", "candidate_vbmm_27", "candidate_vcat_15", "candidate_vcat_16",
  "candidate_vto_copy_56", "candidate_vto_copy_57", "candidate_vbmm_28", "candidate_vmul_32", "candidate_vadd_17", "candidate_vsub_18", "candidate_vgt_9", "candidate_vmasked_fill_9", "candidate_vsoftmax_9",
  "candidate_vto_copy_58", "candidate_vto_copy_59", "candidate_vto_copy_60", "candidate_vbmm_30", "candidate_vmul_33", "candidate_vadd_18", "candidate_vsub_19", "candidate_vgt_10", "candidate_vmasked_fill_10",
  "candidate_vsoftmax_10", "candidate_vto_copy_61", "candidate_vto_copy_62", "candidate_vto_copy_63", "candidate_vbmm_32", "candidate_vmul_34", "candidate_vadd_19", "candidate_vsub_20", "candidate_vgt_11",
  "candidate_vmasked_fill_11", "candidate_vsoftmax_11", "candidate_vto_copy_64", "candidate_vindex_put", "candidate_vmm_4", "candidate_vbmm_34", "candidate_vbmm_35", "candidate_vto_copy_65", "candidate_vsoftmax_backward_data",
  "candidate_vmasked_fill_12", "candidate_vmul_35", "candidate_vbmm_36", "candidate_vbmm_37", "candidate_vslice_backward", "candidate_vto_copy_66", "candidate_vslice_backward_1", "candidate_vto_copy_67", "candidate_vslice_backward_2",
  "candidate_vbmm_38", "candidate_vbmm_39", "candidate_vto_copy_68", "candidate_vsoftmax_backward_data_1", "candidate_vmasked_fill_13", "candidate_vmul_36", "candidate_vbmm_40", "candidate_vbmm_41", "candidate_vslice_backward_3",
  "candidate_vadd_20", "candidate_vto_copy_69", "candidate_vslice_backward_4", "candidate_vadd_21", "candidate_vto_copy_70", "candidate_vslice_backward_5", "candidate_vadd_22", "candidate_vbmm_42", "candidate_vbmm_43",
  "candidate_vto_copy_71", "candidate_vsoftmax_backward_data_2", "candidate_vmasked_fill_14", "candidate_vmul_37", "candidate_vbmm_44", "candidate_vbmm_45", "candidate_vslice_backward_6", "candidate_vadd_23", "candidate_vto_copy_72",
  "candidate_vslice_backward_7", "candidate_vadd_24", "candidate_vto_copy_73", "candidate_vslice_backward_8", "candidate_vadd_25", "candidate_vfill", "candidate_vslice_scatter", "candidate_vfill_1", "candidate_vslice_scatter_1",
  "candidate_vfill_2", "candidate_vslice_scatter_2", "candidate_vfill_3", "candidate_vslice_scatter_3", "candidate_vfill_4", "candidate_vslice_scatter_4", "candidate_vfill_5", "candidate_vslice_scatter_5", "candidate_vsum_1",
  "candidate_vbmm_46", "candidate_vbmm_47", "candidate_vadd_26", "candidate_vselect_backward", "candidate_vslice_backward_9", "candidate_vslice_backward_10", "candidate_vslice_backward_11", "candidate_vslice_backward_12", "candidate_vbmm_48",
  "candidate_vbmm_49", "candidate_vto_copy_74", "candidate_vsoftmax_backward_data_3", "candidate_vmasked_fill_15", "candidate_vmul_38", "candidate_vbmm_50", "candidate_vbmm_51", "candidate_vslice_backward_13", "candidate_vto_copy_75",
  "candidate_vslice_backward_14", "candidate_vto_copy_76", "candidate_vslice_backward_15", "candidate_vbmm_52", "candidate_vbmm_53", "candidate_vto_copy_77", "candidate_vsoftmax_backward_data_4", "candidate_vmasked_fill_16", "candidate_vmul_39",
  "candidate_vbmm_54", "candidate_vbmm_55", "candidate_vslice_backward_16", "candidate_vadd_27", "candidate_vto_copy_78", "candidate_vslice_backward_17", "candidate_vadd_28", "candidate_vto_copy_79", "candidate_vslice_backward_18",
  "candidate_vadd_29", "candidate_vbmm_56", "candidate_vbmm_57", "candidate_vto_copy_80", "candidate_vsoftmax_backward_data_5", "candidate_vmasked_fill_17", "candidate_vmul_40", "candidate_vbmm_58", "candidate_vbmm_59",
  "candidate_vslice_backward_19", "candidate_vadd_30", "candidate_vto_copy_81", "candidate_vslice_backward_20", "candidate_vadd_31", "candidate_vto_copy_82", "candidate_vslice_backward_21", "candidate_vadd_32", "candidate_vfill_6",
  "candidate_vslice_scatter_6", "candidate_vfill_7", "candidate_vslice_scatter_7", "candidate_vfill_8", "candidate_vslice_scatter_8", "candidate_vfill_9", "candidate_vslice_scatter_9", "candidate_vfill_10", "candidate_vslice_scatter_10",
  "candidate_vfill_11", "candidate_vslice_scatter_11", "candidate_vsum_2", "candidate_vbmm_60", "candidate_vbmm_61", "candidate_vadd_33", "candidate_vselect_backward_1", "candidate_vslice_backward_22", "candidate_vadd_34",
  "candidate_vslice_backward_23", "candidate_vadd_35", "candidate_vslice_backward_24", "candidate_vadd_36", "candidate_vslice_backward_25", "candidate_vadd_37", "candidate_vbmm_62", "candidate_vbmm_63", "candidate_vto_copy_83",
  "candidate_vsoftmax_backward_data_6", "candidate_vmasked_fill_18", "candidate_vmul_41", "candidate_vbmm_64", "candidate_vbmm_65", "candidate_vslice_backward_26", "candidate_vto_copy_84", "candidate_vslice_backward_27", "candidate_vto_copy_85",
  "candidate_vslice_backward_28", "candidate_vbmm_66", "candidate_vbmm_67", "candidate_vto_copy_86", "candidate_vsoftmax_backward_data_7", "candidate_vmasked_fill_19", "candidate_vmul_42", "candidate_vbmm_68", "candidate_vbmm_69",
  "candidate_vslice_backward_29", "candidate_vadd_38", "candidate_vto_copy_87", "candidate_vslice_backward_30", "candidate_vadd_39", "candidate_vto_copy_88", "candidate_vslice_backward_31", "candidate_vadd_40", "candidate_vbmm_70",
  "candidate_vbmm_71", "candidate_vto_copy_89", "candidate_vsoftmax_backward_data_8", "candidate_vmasked_fill_20", "candidate_vmul_43", "candidate_vbmm_72", "candidate_vbmm_73", "candidate_vslice_backward_32", "candidate_vadd_41",
  "candidate_vto_copy_90", "candidate_vslice_backward_33", "candidate_vadd_42", "candidate_vto_copy_91", "candidate_vslice_backward_34", "candidate_vadd_43", "candidate_vfill_12", "candidate_vslice_scatter_12", "candidate_vfill_13",
  "candidate_vslice_scatter_13", "candidate_vfill_14", "candidate_vslice_scatter_14", "candidate_vfill_15", "candidate_vslice_scatter_15", "candidate_vfill_16", "candidate_vslice_scatter_16", "candidate_vfill_17", "candidate_vslice_scatter_17",
  "candidate_vsum_3", "candidate_vbmm_74", "candidate_vbmm_75", "candidate_vadd_44", "candidate_vselect_backward_2", "candidate_vslice_backward_35", "candidate_vadd_45", "candidate_vslice_backward_36", "candidate_vadd_46",
  "candidate_vslice_backward_37", "candidate_vadd_47", "candidate_vslice_backward_38", "candidate_vadd_48", "candidate_vbmm_76", "candidate_vbmm_77", "candidate_vto_copy_92", "candidate_vsoftmax_backward_data_9", "candidate_vmasked_fill_21",
  "candidate_vmul_44", "candidate_vbmm_78", "candidate_vbmm_79", "candidate_vslice_backward_39", "candidate_vto_copy_93", "candidate_vslice_backward_40", "candidate_vto_copy_94", "candidate_vslice_backward_41", "candidate_vbmm_80",
  "candidate_vbmm_81", "candidate_vto_copy_95", "candidate_vsoftmax_backward_data_10", "candidate_vmasked_fill_22", "candidate_vmul_45", "candidate_vbmm_82", "candidate_vbmm_83", "candidate_vslice_backward_42", "candidate_vadd_49",
  "candidate_vto_copy_96", "candidate_vslice_backward_43", "candidate_vadd_50", "candidate_vto_copy_97", "candidate_vslice_backward_44", "candidate_vadd_51", "candidate_vbmm_84", "candidate_vbmm_85", "candidate_vto_copy_98",
  "candidate_vsoftmax_backward_data_11", "candidate_vmasked_fill_23", "candidate_vmul_46", "candidate_vbmm_86", "candidate_vbmm_87", "candidate_vslice_backward_45", "candidate_vadd_52", "candidate_vto_copy_99", "candidate_vslice_backward_46",
  "candidate_vadd_53", "candidate_vto_copy_100", "candidate_vslice_backward_47", "candidate_vadd_54", "candidate_vfill_18", "candidate_vslice_scatter_18", "candidate_vfill_19", "candidate_vslice_scatter_19", "candidate_vfill_20",
  "candidate_vslice_scatter_20", "candidate_vfill_21", "candidate_vslice_scatter_21", "candidate_vfill_22", "candidate_vslice_scatter_22", "candidate_vfill_23", "candidate_vslice_scatter_23", "candidate_vsum_4", "candidate_vbmm_88",
  "candidate_vbmm_89", "candidate_vadd_55", "candidate_vselect_backward_3", "candidate_vslice_backward_48", "candidate_vadd_56", "candidate_vslice_backward_49", "candidate_vadd_57", "candidate_vslice_backward_50", "candidate_vadd_58",
  "candidate_vslice_backward_51", "candidate_vadd_59", "candidate_vcat_19", "candidate_vindex_put_1", "candidate_vmul_47", "candidate_vmul_48", "candidate_vselect_backward_4", "candidate_vneg_2", "candidate_vselect_backward_5",
  "candidate_vadd_60", "candidate_vadd_61", "candidate_vmul_49", "candidate_vmul_50", "candidate_vselect_backward_6", "candidate_vneg_3", "candidate_vselect_backward_7", "candidate_vadd_62", "candidate_vadd_63",
  "candidate_vcat_20", "candidate_vto_copy_101", "candidate_vmul_51", "candidate_vmul_52", "candidate_vmul_53", "candidate_vsum_5", "candidate_vpow_6", "candidate_vmul_54", "candidate_vmul_55",
  "candidate_vdiv_3", "candidate_vpow_7", "candidate_vmul_56", "candidate_vmul_57", "candidate_vadd_64", "candidate_vto_copy_102", "candidate_vcat_21", "candidate_vmm_5", "candidate_vmm_6",
  "candidate_vto_copy_103", "candidate_vmul_58", "candidate_vmul_59", "candidate_vmul_60", "candidate_vsum_6", "candidate_vpow_8", "candidate_vmul_61", "candidate_vmul_62", "candidate_vdiv_4",
  "candidate_vpow_9", "candidate_vmul_63", "candidate_vmul_64", "candidate_vadd_65", "candidate_vto_copy_104", "candidate_vmm_7", "candidate_vadd_66", "candidate_vindex_put_2"]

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

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_dx.FPWitness

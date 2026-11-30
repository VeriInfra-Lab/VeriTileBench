import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Transfer
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalHead
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalOutput
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows01
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows05
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows09
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows13
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows17
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows21
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows25
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalRows29

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
def originalTail (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [
    originalRows01 rest,
    originalRows05 rest,
    originalRows09 rest,
    originalRows13 rest,
    originalRows17 rest,
    originalRows21 rest,
    originalRows25 rest,
    originalRows29 rest
  ]

theorem original_tail_frame (rest : Algebra Word) :
    ("vaddcdiv" : RegionName) ∉ (originalTail rest).writes := by
  change ("vaddcdiv" : RegionName) ∉ ([
    "vto_copy_1", "vmul_2", "vlerp_1", "vmul_3", "vaddcmul_1", "vsqrt_1",
    "vdiv_1", "vadd_1", "vaddcdiv_1", "vto_copy_2", "vmul_4", "vlerp_2",
    "vmul_5", "vaddcmul_2", "vsqrt_2", "vdiv_2", "vadd_2", "vaddcdiv_2",
    "vto_copy_3", "vmul_6", "vlerp_3", "vmul_7", "vaddcmul_3", "vsqrt_3",
    "vdiv_3", "vadd_3", "vaddcdiv_3", "vto_copy_4", "vmul_8", "vlerp_4",
    "vmul_9", "vaddcmul_4", "vsqrt_4", "vdiv_4", "vadd_4", "vaddcdiv_4",
    "vto_copy_5", "vmul_10", "vlerp_5", "vmul_11", "vaddcmul_5", "vsqrt_5",
    "vdiv_5", "vadd_5", "vaddcdiv_5", "vto_copy_6", "vmul_12", "vlerp_6",
    "vmul_13", "vaddcmul_6", "vsqrt_6", "vdiv_6", "vadd_6", "vaddcdiv_6",
    "vto_copy_7", "vmul_14", "vlerp_7", "vmul_15", "vaddcmul_7", "vsqrt_7",
    "vdiv_7", "vadd_7", "vaddcdiv_7", "vto_copy_8", "vmul_16", "vlerp_8",
    "vmul_17", "vaddcmul_8", "vsqrt_8", "vdiv_8", "vadd_8", "vaddcdiv_8",
    "vto_copy_9", "vmul_18", "vlerp_9", "vmul_19", "vaddcmul_9", "vsqrt_9",
    "vdiv_9", "vadd_9", "vaddcdiv_9", "vto_copy_10", "vmul_20", "vlerp_10",
    "vmul_21", "vaddcmul_10", "vsqrt_10", "vdiv_10", "vadd_10", "vaddcdiv_10",
    "vto_copy_11", "vmul_22", "vlerp_11", "vmul_23", "vaddcmul_11", "vsqrt_11",
    "vdiv_11", "vadd_11", "vaddcdiv_11", "vto_copy_12", "vmul_24", "vlerp_12",
    "vmul_25", "vaddcmul_12", "vsqrt_12", "vdiv_12", "vadd_12", "vaddcdiv_12",
    "vto_copy_13", "vmul_26", "vlerp_13", "vmul_27", "vaddcmul_13", "vsqrt_13",
    "vdiv_13", "vadd_13", "vaddcdiv_13", "vto_copy_14", "vmul_28", "vlerp_14",
    "vmul_29", "vaddcmul_14", "vsqrt_14", "vdiv_14", "vadd_14", "vaddcdiv_14",
    "vto_copy_15", "vmul_30", "vlerp_15", "vmul_31", "vaddcmul_15", "vsqrt_15",
    "vdiv_15", "vadd_15", "vaddcdiv_15", "vto_copy_16", "vmul_32", "vlerp_16",
    "vmul_33", "vaddcmul_16", "vsqrt_16", "vdiv_16", "vadd_16", "vaddcdiv_16",
    "vto_copy_17", "vmul_34", "vlerp_17", "vmul_35", "vaddcmul_17", "vsqrt_17",
    "vdiv_17", "vadd_17", "vaddcdiv_17", "vto_copy_18", "vmul_36", "vlerp_18",
    "vmul_37", "vaddcmul_18", "vsqrt_18", "vdiv_18", "vadd_18", "vaddcdiv_18",
    "vto_copy_19", "vmul_38", "vlerp_19", "vmul_39", "vaddcmul_19", "vsqrt_19",
    "vdiv_19", "vadd_19", "vaddcdiv_19", "vto_copy_20", "vmul_40", "vlerp_20",
    "vmul_41", "vaddcmul_20", "vsqrt_20", "vdiv_20", "vadd_20", "vaddcdiv_20",
    "vto_copy_21", "vmul_42", "vlerp_21", "vmul_43", "vaddcmul_21", "vsqrt_21",
    "vdiv_21", "vadd_21", "vaddcdiv_21", "vto_copy_22", "vmul_44", "vlerp_22",
    "vmul_45", "vaddcmul_22", "vsqrt_22", "vdiv_22", "vadd_22", "vaddcdiv_22",
    "vto_copy_23", "vmul_46", "vlerp_23", "vmul_47", "vaddcmul_23", "vsqrt_23",
    "vdiv_23", "vadd_23", "vaddcdiv_23", "vto_copy_24", "vmul_48", "vlerp_24",
    "vmul_49", "vaddcmul_24", "vsqrt_24", "vdiv_24", "vadd_24", "vaddcdiv_24",
    "vto_copy_25", "vmul_50", "vlerp_25", "vmul_51", "vaddcmul_25", "vsqrt_25",
    "vdiv_25", "vadd_25", "vaddcdiv_25", "vto_copy_26", "vmul_52", "vlerp_26",
    "vmul_53", "vaddcmul_26", "vsqrt_26", "vdiv_26", "vadd_26", "vaddcdiv_26",
    "vto_copy_27", "vmul_54", "vlerp_27", "vmul_55", "vaddcmul_27", "vsqrt_27",
    "vdiv_27", "vadd_27", "vaddcdiv_27", "vto_copy_28", "vmul_56", "vlerp_28",
    "vmul_57", "vaddcmul_28", "vsqrt_28", "vdiv_28", "vadd_28", "vaddcdiv_28",
    "vto_copy_29", "vmul_58", "vlerp_29", "vmul_59", "vaddcmul_29", "vsqrt_29",
    "vdiv_29", "vadd_29", "vaddcdiv_29", "vto_copy_30", "vmul_60", "vlerp_30",
    "vmul_61", "vaddcmul_30", "vsqrt_30", "vdiv_30", "vadd_30", "vaddcdiv_30",
    "vto_copy_31", "vmul_62", "vlerp_31", "vmul_63", "vaddcmul_31", "vsqrt_31",
    "vdiv_31", "vadd_31", "vaddcdiv_31"
  ] : List RegionName)
  decide +kernel

def originalPlan (rest : Algebra Word) : Plan (model rest) :=
  Plan.join [originalHead rest,originalTail rest,original288Plan rest,original289Plan rest]

theorem original_source (rest : Algebra Word) :
    Kernels.original.surfaceBody=(originalPlan rest).body := rfl

attribute [local irreducible] original288Execution original289Execution in
theorem original_whole (rest : Algebra Word) (s : State Word)
    (hp : s.mem "parameter0" 0=Cell.mk .real negZero)
    (hx : s.mem "input0" 0=Cell.mk .bf16 posZero) :
    ∃ t, run (model rest) Kernels.original.surfaceBody s=some t ∧
      Safety.traceSafeList (model rest) bounds Kernels.original.surfaceBody s ∧
      t.mem "out" 0=Cell.mk .real negZero := by
  refine Plan.compose (originalHead rest) (originalTail rest)
    (original288Plan rest) (original289Plan rest)
    Kernels.original.surfaceBody (original_source rest) s
    (fun state => state.mem "vaddcdiv" 0 = Cell.mk .real negZero)
    (fun state => state.mem "vstack" 0 = Cell.mk .real negZero)
    (fun state => state.mem "out" 0 = Cell.mk .real negZero) ?_ ?_ ?_ ?_
  · exact original_head_word rest s hp hx
  · intro a observed
    exact (((originalTail rest).execute a).frame "vaddcdiv" 0 (original_tail_frame rest)).trans observed
  · intro a observed
    exact original_gather_word rest a observed
  · intro a observed
    exact original_output_word rest a observed


#axiomsClean original_source
#axiomsClean original_whole

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r128_value"),
   ("r100_z", "r128_z"),
   ("r101_value", "r129_value"),
   ("r101_z", "r129_z"),
   ("r102_value", "r130_value"),
   ("r102_z", "r130_z"),
   ("r103_value", "r131_value"),
   ("r103_z", "r131_z"),
   ("r104_value", "r132_value"),
   ("r104_z", "r132_z"),
   ("r105_value", "r133_value"),
   ("r105_z", "r133_z"),
   ("r106_col", "r92_col"),
   ("r106_lane", "r92_lane"),
   ("r106_left", "r92_left"),
   ("r106_right", "r92_right"),
   ("r106_row", "r92_row"),
   ("r106_value", "r92_value"),
   ("r106_z", "r134_z"),
   ("r107_value", "r93_value"),
   ("r107_z", "r93_z"),
   ("r108_col", "r122_col"),
   ("r108_lane", "r122_lane"),
   ("r108_left", "r122_left"),
   ("r108_right", "r122_right"),
   ("r108_row", "r122_row"),
   ("r108_value", "r94_value"),
   ("r108_z", "r94_z"),
   ("r109_col", "r123_col"),
   ("r109_lane", "r123_lane"),
   ("r109_left", "r123_left"),
   ("r109_right", "r123_right"),
   ("r109_row", "r123_row"),
   ("r109_value", "r95_value"),
   ("r109_z", "r95_z"),
   ("r110_value", "r96_value"),
   ("r110_z", "r96_z"),
   ("r111_lane", "r97_lane"),
   ("r111_value", "r97_value"),
   ("r111_z", "r97_z"),
   ("r112_value", "r98_value"),
   ("r112_z", "r98_z"),
   ("r113_value", "r99_value"),
   ("r113_z", "r99_z"),
   ("r114_lane", "r128_lane"),
   ("r114_value", "r100_value"),
   ("r114_z", "r100_z"),
   ("r115_value", "r101_value"),
   ("r115_z", "r101_z"),
   ("r116_value", "r102_value"),
   ("r116_z", "r102_z"),
   ("r117_value", "r103_value"),
   ("r117_z", "r103_z"),
   ("r118_value", "r104_value"),
   ("r118_z", "r104_z"),
   ("r119_value", "r105_value"),
   ("r119_z", "r105_z"),
   ("r120_value", "r106_value"),
   ("r120_z", "r106_z"),
   ("r121_value", "r107_value"),
   ("r121_z", "r107_z"),
   ("r122_col", "r108_col"),
   ("r122_lane", "r108_lane"),
   ("r122_left", "r108_left"),
   ("r122_right", "r108_right"),
   ("r122_row", "r108_row"),
   ("r122_value", "r108_value"),
   ("r122_z", "r136_z"),
   ("r123_col", "r109_col"),
   ("r123_lane", "r109_lane"),
   ("r123_left", "r109_left"),
   ("r123_right", "r109_right"),
   ("r123_row", "r109_row"),
   ("r123_value", "r109_value"),
   ("r123_z", "r137_z"),
   ("r124_col", "r138_col"),
   ("r124_lane", "r138_lane"),
   ("r124_left", "r138_left"),
   ("r124_right", "r138_right"),
   ("r124_row", "r138_row"),
   ("r124_value", "r110_value"),
   ("r124_z", "r110_z"),
   ("r125_value", "r111_value"),
   ("r125_z", "r111_z"),
   ("r126_value", "r112_value"),
   ("r126_z", "r112_z"),
   ("r127_value", "r113_value"),
   ("r127_z", "r113_z"),
   ("r128_lane", "r114_lane"),
   ("r128_value", "r114_value"),
   ("r128_z", "r114_z"),
   ("r129_value", "r115_value"),
   ("r129_z", "r115_z"),
   ("r130_value", "r116_value"),
   ("r130_z", "r116_z"),
   ("r131_value", "r117_value"),
   ("r131_z", "r117_z"),
   ("r132_value", "r118_value"),
   ("r132_z", "r118_z"),
   ("r133_value", "r119_value"),
   ("r133_z", "r119_z"),
   ("r134_value", "r120_value"),
   ("r134_z", "r120_z"),
   ("r135_value", "r121_value"),
   ("r135_z", "r121_z"),
   ("r136_value", "r122_value"),
   ("r136_z", "r122_z"),
   ("r137_value", "r123_value"),
   ("r137_z", "r123_z"),
   ("r138_col", "r124_col"),
   ("r138_lane", "r124_lane"),
   ("r138_left", "r124_left"),
   ("r138_right", "r124_right"),
   ("r138_row", "r124_row"),
   ("r138_value", "r124_value"),
   ("r139_value", "r125_value"),
   ("r139_z", "r125_z"),
   ("r92_col", "r106_col"),
   ("r92_lane", "r106_lane"),
   ("r92_left", "r106_left"),
   ("r92_right", "r106_right"),
   ("r92_row", "r106_row"),
   ("r92_value", "r134_value"),
   ("r93_value", "r135_value"),
   ("r93_z", "r135_z"),
   ("r94_value", "r136_value"),
   ("r94_z", "r108_z"),
   ("r95_value", "r137_value"),
   ("r95_z", "r109_z"),
   ("r96_value", "r138_value"),
   ("r96_z", "r124_z"),
   ("r97_lane", "r111_lane"),
   ("r97_value", "r139_value"),
   ("r97_z", "r139_z"),
   ("r98_value", "r126_value"),
   ("r98_z", "r126_z"),
   ("r99_value", "r127_value"),
   ("r99_z", "r127_z")]

private def regionStrings : List (String × String) :=
  [("vcat_4", "vcat_8"),
   ("vcat_5", "vcat_7"),
   ("vcat_6", "vcat_4"),
   ("vcat_7", "vcat_5"),
   ("vcat_8", "vcat_6"),
   ("vdiv", "vdiv_2"),
   ("vdiv_1", "vdiv_3"),
   ("vdiv_2", "vdiv"),
   ("vdiv_3", "vdiv_1"),
   ("vmul_29", "vmul_47"),
   ("vmul_30", "vmul_48"),
   ("vmul_31", "vmul_43"),
   ("vmul_32", "vmul_44"),
   ("vmul_33", "vmul_45"),
   ("vmul_34", "vmul_46"),
   ("vmul_35", "vmul_29"),
   ("vmul_36", "vmul_30"),
   ("vmul_37", "vmul_31"),
   ("vmul_38", "vmul_32"),
   ("vmul_39", "vmul_33"),
   ("vmul_40", "vmul_34"),
   ("vmul_41", "vmul_35"),
   ("vmul_42", "vmul_36"),
   ("vmul_43", "vmul_37"),
   ("vmul_44", "vmul_38"),
   ("vmul_45", "vmul_39"),
   ("vmul_46", "vmul_40"),
   ("vmul_47", "vmul_41"),
   ("vmul_48", "vmul_42"),
   ("vpow_3", "vpow_7"),
   ("vpow_4", "vpow_8"),
   ("vpow_5", "vpow_3"),
   ("vpow_6", "vpow_4"),
   ("vpow_7", "vpow_5"),
   ("vpow_8", "vpow_6"),
   ("vto_copy_16", "vto_copy_20"),
   ("vto_copy_18", "vto_copy_22"),
   ("vto_copy_20", "vto_copy_16"),
   ("vto_copy_22", "vto_copy_18"),
   ("vto_copy_24", "vto_copy_28"),
   ("vto_copy_25", "vto_copy_29"),
   ("vto_copy_26", "vto_copy_30"),
   ("vto_copy_27", "vto_copy_31"),
   ("vto_copy_28", "vto_copy_24"),
   ("vto_copy_29", "vto_copy_25"),
   ("vto_copy_30", "vto_copy_26"),
   ("vto_copy_31", "vto_copy_27")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["out", "vadd_11", "vadd_13", "vadd_14",
   "vadd_15", "vcat_6", "vcat_7", "vcat_8",
   "vdiv_2", "vdiv_3", "vmm_6", "vmm_7",
   "vmm_8", "vmm_9", "vmul_35", "vmul_36",
   "vmul_37", "vmul_38", "vmul_39", "vmul_40",
   "vmul_41", "vmul_42", "vmul_43", "vmul_44",
   "vmul_45", "vmul_46", "vmul_47", "vmul_48",
   "vpow_5", "vpow_6", "vpow_7", "vpow_8",
   "vrsqrt", "vrsqrt_1", "vsum_2", "vsum_3",
   "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_20",
   "vto_copy_22", "vto_copy_28", "vto_copy_29", "vto_copy_3",
   "vto_copy_30", "vto_copy_31", "vto_copy_4", "vto_copy_5"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

attribute [local irreducible] relabel in
theorem transfer (M : Algebra Word) (a b : List ComputeStmt) (s t : State Word)
    (binding : ProgramCorrespondence names a b)
    (caps : Transfers M former (sourceBounds names limits) a)
    (old : Trace M former a (relabel names.symm s) t) :
    Trace M limits b s (relabel names t) :=
  binding.transfer_trace M limits s t old.ran
    (trace M former (sourceBounds names limits) a caps _ old.safe)

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceTailSource

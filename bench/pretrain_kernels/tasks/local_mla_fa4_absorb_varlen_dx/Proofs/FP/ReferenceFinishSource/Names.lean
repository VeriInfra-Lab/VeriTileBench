import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceFinishSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r97_value"),
   ("r100_z", "r97_z"),
   ("r101_value", "r98_value"),
   ("r101_z", "r98_z"),
   ("r102_value", "r99_value"),
   ("r102_z", "r99_z"),
   ("r103_value", "r100_value"),
   ("r103_z", "r100_z"),
   ("r104_value", "r101_value"),
   ("r104_z", "r101_z"),
   ("r105_value", "r102_value"),
   ("r105_z", "r102_z"),
   ("r106_value", "r103_value"),
   ("r106_z", "r103_z"),
   ("r107_value", "r104_value"),
   ("r107_z", "r104_z"),
   ("r108_value", "r105_value"),
   ("r108_z", "r105_z"),
   ("r109_value", "r106_value"),
   ("r109_z", "r106_z"),
   ("r110_value", "r107_value"),
   ("r110_z", "r107_z"),
   ("r111_value", "r108_value"),
   ("r111_z", "r108_z"),
   ("r112_col", "r115_col"),
   ("r112_lane", "r115_lane"),
   ("r112_left", "r115_left"),
   ("r112_right", "r115_right"),
   ("r112_row", "r115_row"),
   ("r112_value", "r109_value"),
   ("r112_z", "r109_z"),
   ("r113_value", "r110_value"),
   ("r113_z", "r110_z"),
   ("r114_value", "r111_value"),
   ("r114_z", "r111_z"),
   ("r115_col", "r112_col"),
   ("r115_lane", "r112_lane"),
   ("r115_left", "r112_left"),
   ("r115_right", "r112_right"),
   ("r115_row", "r112_row"),
   ("r115_value", "r112_value"),
   ("r115_z", "r148_z"),
   ("r116_value", "r113_value"),
   ("r116_z", "r113_z"),
   ("r117_lane", "r120_lane"),
   ("r117_value", "r114_value"),
   ("r117_z", "r114_z"),
   ("r118_value", "r115_value"),
   ("r118_z", "r115_z"),
   ("r119_value", "r116_value"),
   ("r119_z", "r116_z"),
   ("r120_lane", "r117_lane"),
   ("r120_value", "r117_value"),
   ("r120_z", "r117_z"),
   ("r121_value", "r118_value"),
   ("r121_z", "r118_z"),
   ("r122_value", "r119_value"),
   ("r122_z", "r119_z"),
   ("r123_value", "r120_value"),
   ("r123_z", "r120_z"),
   ("r124_value", "r121_value"),
   ("r124_z", "r121_z"),
   ("r125_value", "r122_value"),
   ("r125_z", "r122_z"),
   ("r126_value", "r123_value"),
   ("r126_z", "r123_z"),
   ("r127_value", "r124_value"),
   ("r127_z", "r124_z"),
   ("r128_col", "r131_col"),
   ("r128_lane", "r131_lane"),
   ("r128_left", "r131_left"),
   ("r128_right", "r131_right"),
   ("r128_row", "r131_row"),
   ("r128_value", "r125_value"),
   ("r128_z", "r125_z"),
   ("r129_col", "r132_col"),
   ("r129_lane", "r132_lane"),
   ("r129_left", "r132_left"),
   ("r129_right", "r132_right"),
   ("r129_row", "r132_row"),
   ("r129_value", "r126_value"),
   ("r129_z", "r126_z"),
   ("r130_value", "r127_value"),
   ("r130_z", "r127_z"),
   ("r131_col", "r128_col"),
   ("r131_lane", "r128_lane"),
   ("r131_left", "r128_left"),
   ("r131_right", "r128_right"),
   ("r131_row", "r128_row"),
   ("r131_value", "r128_value"),
   ("r131_z", "r146_z"),
   ("r132_col", "r129_col"),
   ("r132_lane", "r129_lane"),
   ("r132_left", "r129_left"),
   ("r132_right", "r129_right"),
   ("r132_row", "r129_row"),
   ("r132_value", "r129_value"),
   ("r132_z", "r144_z"),
   ("r133_value", "r130_value"),
   ("r133_z", "r130_z"),
   ("r134_lane", "r137_lane"),
   ("r134_value", "r131_value"),
   ("r134_z", "r131_z"),
   ("r135_value", "r132_value"),
   ("r135_z", "r132_z"),
   ("r136_value", "r133_value"),
   ("r136_z", "r133_z"),
   ("r137_lane", "r134_lane"),
   ("r137_value", "r134_value"),
   ("r137_z", "r134_z"),
   ("r138_value", "r135_value"),
   ("r138_z", "r135_z"),
   ("r139_value", "r136_value"),
   ("r139_z", "r136_z"),
   ("r140_value", "r137_value"),
   ("r140_z", "r137_z"),
   ("r141_value", "r138_value"),
   ("r141_z", "r138_z"),
   ("r142_value", "r139_value"),
   ("r142_z", "r139_z"),
   ("r143_value", "r140_value"),
   ("r143_z", "r140_z"),
   ("r144_col", "r147_col"),
   ("r144_lane", "r147_lane"),
   ("r144_left", "r147_left"),
   ("r144_right", "r147_right"),
   ("r144_row", "r147_row"),
   ("r144_value", "r141_value"),
   ("r144_z", "r141_z"),
   ("r145_value", "r142_value"),
   ("r145_z", "r142_z"),
   ("r146_value", "r143_value"),
   ("r146_z", "r143_z"),
   ("r147_col", "r144_col"),
   ("r147_lane", "r144_lane"),
   ("r147_left", "r144_left"),
   ("r147_right", "r144_right"),
   ("r147_row", "r144_row"),
   ("r147_value", "r144_value"),
   ("r148_value", "r145_value"),
   ("r148_z", "r145_z"),
   ("r88_col", "r91_col"),
   ("r88_group", "r91_group"),
   ("r88_lane", "r91_lane"),
   ("r88_left", "r91_left"),
   ("r88_right", "r91_right"),
   ("r88_row", "r91_row"),
   ("r88_value", "r148_value"),
   ("r89_lane", "r92_lane"),
   ("r89_value", "r146_value"),
   ("r89_z", "r128_z"),
   ("r90_value", "r147_value"),
   ("r90_z", "r129_z"),
   ("r91_col", "r88_col"),
   ("r91_group", "r88_group"),
   ("r91_lane", "r88_lane"),
   ("r91_left", "r88_left"),
   ("r91_right", "r88_right"),
   ("r91_row", "r88_row"),
   ("r91_value", "r88_value"),
   ("r91_z", "r112_z"),
   ("r92_lane", "r89_lane"),
   ("r92_value", "r89_value"),
   ("r92_z", "r89_z"),
   ("r93_value", "r90_value"),
   ("r93_z", "r90_z"),
   ("r94_value", "r91_value"),
   ("r94_z", "r91_z"),
   ("r95_value", "r92_value"),
   ("r95_z", "r92_z"),
   ("r96_value", "r93_value"),
   ("r96_z", "r93_z"),
   ("r97_value", "r94_value"),
   ("r97_z", "r94_z"),
   ("r98_value", "r95_value"),
   ("r98_z", "r95_z"),
   ("r99_value", "r96_value"),
   ("r99_z", "r96_z")]

private def regionStrings : List (String × String) :=
  [("vadd_10", "vadd_9"),
   ("vadd_11", "vadd_10"),
   ("vadd_12", "vadd_11"),
   ("vadd_13", "vadd_12"),
   ("vadd_14", "vadd_13"),
   ("vadd_15", "vadd_14"),
   ("vadd_16", "vadd_15"),
   ("vadd_7", "vadd_16"),
   ("vadd_8", "vadd_7"),
   ("vadd_9", "vadd_8"),
   ("vbmm_2", "vbmm_6"),
   ("vbmm_4", "vbmm_2"),
   ("vbmm_5", "vbmm_7"),
   ("vbmm_6", "vbmm_4"),
   ("vbmm_7", "vbmm_5"),
   ("vcat_10", "vcat_9"),
   ("vcat_11", "vcat_10"),
   ("vcat_7", "vcat_11"),
   ("vcat_8", "vcat_7"),
   ("vcat_9", "vcat_8"),
   ("vdiv_1", "vdiv_3"),
   ("vdiv_2", "vdiv_1"),
   ("vdiv_3", "vdiv_2"),
   ("vmul_22", "vmul_46"),
   ("vmul_23", "vmul_47"),
   ("vmul_24", "vmul_48"),
   ("vmul_25", "vmul_45"),
   ("vmul_26", "vmul_22"),
   ("vmul_27", "vmul_23"),
   ("vmul_28", "vmul_24"),
   ("vmul_29", "vmul_25"),
   ("vmul_30", "vmul_26"),
   ("vmul_31", "vmul_27"),
   ("vmul_32", "vmul_28"),
   ("vmul_33", "vmul_29"),
   ("vmul_34", "vmul_30"),
   ("vmul_35", "vmul_31"),
   ("vmul_36", "vmul_32"),
   ("vmul_37", "vmul_33"),
   ("vmul_38", "vmul_34"),
   ("vmul_39", "vmul_35"),
   ("vmul_40", "vmul_36"),
   ("vmul_41", "vmul_37"),
   ("vmul_42", "vmul_38"),
   ("vmul_43", "vmul_39"),
   ("vmul_44", "vmul_40"),
   ("vmul_45", "vmul_41"),
   ("vmul_46", "vmul_42"),
   ("vmul_47", "vmul_43"),
   ("vmul_48", "vmul_44"),
   ("vpow_4", "vpow_8"),
   ("vpow_5", "vpow_4"),
   ("vpow_6", "vpow_5"),
   ("vpow_7", "vpow_6"),
   ("vpow_8", "vpow_7"),
   ("vto_copy_14", "vto_copy_17"),
   ("vto_copy_15", "vto_copy_22"),
   ("vto_copy_17", "vto_copy_14"),
   ("vto_copy_18", "vto_copy_15"),
   ("vto_copy_20", "vto_copy_18"),
   ("vto_copy_22", "vto_copy_20"),
   ("vto_copy_26", "vto_copy_30"),
   ("vto_copy_27", "vto_copy_31"),
   ("vto_copy_28", "vto_copy_26"),
   ("vto_copy_29", "vto_copy_27"),
   ("vto_copy_30", "vto_copy_28"),
   ("vto_copy_31", "vto_copy_29")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_cp_absorb_dx.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["out", "vadd_10", "vadd_11", "vadd_12",
   "vadd_13", "vadd_14", "vadd_15", "vadd_16",
   "vadd_8", "vadd_9", "vbmm_4", "vbmm_6",
   "vbmm_7", "vcat_10", "vcat_11", "vcat_8",
   "vcat_9", "vdiv_2", "vdiv_3", "vmm_6",
   "vmm_7", "vmm_8", "vmm_9", "vmul_26",
   "vmul_27", "vmul_28", "vmul_29", "vmul_30",
   "vmul_31", "vmul_32", "vmul_33", "vmul_34",
   "vmul_35", "vmul_36", "vmul_37", "vmul_38",
   "vmul_39", "vmul_40", "vmul_41", "vmul_42",
   "vmul_43", "vmul_44", "vmul_45", "vmul_46",
   "vmul_47", "vmul_48", "vneg", "vneg_1",
   "vpow_5", "vpow_6", "vpow_7", "vpow_8",
   "vrsqrt", "vrsqrt_1", "vslice_backward", "vslice_backward_1",
   "vslice_backward_2", "vslice_backward_3", "vsum_1", "vsum_2",
   "vsum_3", "vto_copy", "vto_copy_1", "vto_copy_17",
   "vto_copy_18", "vto_copy_2", "vto_copy_20", "vto_copy_22",
   "vto_copy_28", "vto_copy_29", "vto_copy_3", "vto_copy_30",
   "vto_copy_31", "vto_copy_4", "vto_copy_5"]

/-- The moved tail uses the destination's declared capacity for every accessed region.
The other regions are only used in the donor's full-program capacity record. -/
def former (r : RegionName) : Nat :=
  if r ∈ ports then sourceBounds names limits r else 1048576

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r := by
  simp [former, seen]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceFinishSource

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceKeySourceNormalizeKey

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r120_value"),
   ("r100_z", "r120_z"),
   ("r101_lane", "r111_lane"),
   ("r101_value", "r121_value"),
   ("r101_z", "r121_z"),
   ("r102_value", "r122_value"),
   ("r102_z", "r112_z"),
   ("r103_value", "r113_value"),
   ("r103_z", "r113_z"),
   ("r104_value", "r114_value"),
   ("r104_z", "r114_z"),
   ("r105_value", "r115_value"),
   ("r105_z", "r115_z"),
   ("r106_value", "r116_value"),
   ("r106_z", "r116_z"),
   ("r107_value", "r97_value"),
   ("r107_z", "r97_z"),
   ("r108_value", "r98_value"),
   ("r108_z", "r98_z"),
   ("r109_value", "r99_value"),
   ("r109_z", "r99_z"),
   ("r110_value", "r100_value"),
   ("r110_z", "r100_z"),
   ("r111_lane", "r101_lane"),
   ("r111_value", "r101_value"),
   ("r111_z", "r101_z"),
   ("r112_col", "r122_col"),
   ("r112_lane", "r122_lane"),
   ("r112_left", "r122_left"),
   ("r112_right", "r122_right"),
   ("r112_row", "r122_row"),
   ("r112_value", "r102_value"),
   ("r112_z", "r102_z"),
   ("r113_value", "r103_value"),
   ("r113_z", "r103_z"),
   ("r114_value", "r104_value"),
   ("r114_z", "r104_z"),
   ("r115_value", "r105_value"),
   ("r115_z", "r105_z"),
   ("r116_value", "r106_value"),
   ("r116_z", "r106_z"),
   ("r117_value", "r107_value"),
   ("r117_z", "r107_z"),
   ("r118_value", "r108_value"),
   ("r118_z", "r108_z"),
   ("r119_value", "r109_value"),
   ("r119_z", "r109_z"),
   ("r120_value", "r110_value"),
   ("r120_z", "r110_z"),
   ("r121_value", "r111_value"),
   ("r121_z", "r111_z"),
   ("r122_col", "r112_col"),
   ("r122_lane", "r112_lane"),
   ("r122_left", "r112_left"),
   ("r122_right", "r112_right"),
   ("r122_row", "r112_row"),
   ("r122_value", "r112_value"),
   ("r97_value", "r117_value"),
   ("r97_z", "r117_z"),
   ("r98_value", "r118_value"),
   ("r98_z", "r118_z"),
   ("r99_value", "r119_value"),
   ("r99_z", "r119_z")]

private def regionStrings : List (String × String) :=
  [("vcat_7", "vcat_8"),
   ("vcat_8", "vcat_7"),
   ("vdiv", "vdiv_2"),
   ("vdiv_2", "vdiv"),
   ("vmul_30", "vmul_40"),
   ("vmul_31", "vmul_41"),
   ("vmul_32", "vmul_37"),
   ("vmul_33", "vmul_38"),
   ("vmul_34", "vmul_39"),
   ("vmul_35", "vmul_30"),
   ("vmul_36", "vmul_31"),
   ("vmul_37", "vmul_32"),
   ("vmul_38", "vmul_33"),
   ("vmul_39", "vmul_34"),
   ("vmul_40", "vmul_35"),
   ("vmul_41", "vmul_36"),
   ("vpow_3", "vpow_5"),
   ("vpow_4", "vpow_6"),
   ("vpow_5", "vpow_3"),
   ("vpow_6", "vpow_4"),
   ("vto_copy_20", "vto_copy_22"),
   ("vto_copy_22", "vto_copy_20"),
   ("vto_copy_26", "vto_copy_28"),
   ("vto_copy_27", "vto_copy_29"),
   ("vto_copy_28", "vto_copy_26"),
   ("vto_copy_29", "vto_copy_27")]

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
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["vadd_11", "vadd_13", "vcat_8", "vdiv_2",
   "vmm_6", "vmm_7", "vmul_35", "vmul_36",
   "vmul_37", "vmul_38", "vmul_39", "vmul_40",
   "vmul_41", "vpow_5", "vpow_6", "vrsqrt_1",
   "vsum_2", "vto_copy_22", "vto_copy_28", "vto_copy_29",
   "vto_copy_3", "vto_copy_4"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceKeySourceNormalizeKey

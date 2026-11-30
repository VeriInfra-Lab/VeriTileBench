import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.QueryRmsSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r130_value", "r148_value"),
   ("r130_z", "r148_z"),
   ("r131_value", "r146_value"),
   ("r131_z", "r146_z"),
   ("r132_value", "r147_value"),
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
   ("r148_z", "r145_z")]

private def regionStrings : List (String × String) :=
  [("vadd_14", "vadd_16"),
   ("vadd_15", "vadd_14"),
   ("vadd_16", "vadd_15"),
   ("vdiv_2", "vdiv_3"),
   ("vdiv_3", "vdiv_2"),
   ("vmul_38", "vmul_46"),
   ("vmul_39", "vmul_47"),
   ("vmul_40", "vmul_48"),
   ("vmul_41", "vmul_45"),
   ("vmul_42", "vmul_38"),
   ("vmul_43", "vmul_39"),
   ("vmul_44", "vmul_40"),
   ("vmul_45", "vmul_41"),
   ("vmul_46", "vmul_42"),
   ("vmul_47", "vmul_43"),
   ("vmul_48", "vmul_44"),
   ("vpow_6", "vpow_8"),
   ("vpow_7", "vpow_6"),
   ("vpow_8", "vpow_7"),
   ("vto_copy_18", "vto_copy_20"),
   ("vto_copy_20", "vto_copy_18"),
   ("vto_copy_28", "vto_copy_30"),
   ("vto_copy_29", "vto_copy_31"),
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
abbrev former := local_mla_fa4_absorb_varlen_dx.ReferenceFinishSource.former
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["out", "vadd_15", "vadd_16", "vdiv_3",
   "vmm_7", "vmm_8", "vmm_9", "vmul_42",
   "vmul_43", "vmul_44", "vmul_45", "vmul_46",
   "vmul_47", "vmul_48", "vpow_7", "vpow_8",
   "vrsqrt", "vsum_3", "vto_copy", "vto_copy_1",
   "vto_copy_20", "vto_copy_30", "vto_copy_31"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.QueryRmsSource

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.HeadReduceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r109_value"),
   ("r100_z", "r109_z"),
   ("r101_value", "r110_value"),
   ("r101_z", "r110_z"),
   ("r102_value", "r111_value"),
   ("r102_z", "r111_z"),
   ("r103_lane", "r112_lane"),
   ("r103_value", "r112_value"),
   ("r103_z", "r112_z"),
   ("r104_col", "r113_col"),
   ("r104_group", "r113_group"),
   ("r104_lane", "r113_lane"),
   ("r104_left", "r113_left"),
   ("r104_right", "r113_right"),
   ("r104_row", "r113_row"),
   ("r104_value", "r95_value"),
   ("r104_z", "r95_z"),
   ("r105_col", "r114_col"),
   ("r105_group", "r114_group"),
   ("r105_lane", "r114_lane"),
   ("r105_left", "r114_left"),
   ("r105_right", "r114_right"),
   ("r105_row", "r114_row"),
   ("r105_value", "r96_value"),
   ("r105_z", "r96_z"),
   ("r106_value", "r97_value"),
   ("r106_z", "r97_z"),
   ("r107_value", "r98_value"),
   ("r107_z", "r98_z"),
   ("r108_value", "r99_value"),
   ("r108_z", "r99_z"),
   ("r109_value", "r100_value"),
   ("r109_z", "r100_z"),
   ("r110_value", "r101_value"),
   ("r110_z", "r101_z"),
   ("r111_value", "r102_value"),
   ("r111_z", "r102_z"),
   ("r112_lane", "r103_lane"),
   ("r112_value", "r103_value"),
   ("r112_z", "r103_z"),
   ("r113_col", "r104_col"),
   ("r113_group", "r104_group"),
   ("r113_lane", "r104_lane"),
   ("r113_left", "r104_left"),
   ("r113_right", "r104_right"),
   ("r113_row", "r104_row"),
   ("r113_value", "r104_value"),
   ("r114_col", "r105_col"),
   ("r114_group", "r105_group"),
   ("r114_lane", "r105_lane"),
   ("r114_left", "r105_left"),
   ("r114_right", "r105_right"),
   ("r114_row", "r105_row"),
   ("r114_value", "r105_value"),
   ("r115_value", "r106_value"),
   ("r115_z", "r106_z"),
   ("r116_value", "r107_value"),
   ("r116_z", "r107_z"),
   ("r95_value", "r113_value"),
   ("r95_z", "r104_z"),
   ("r96_value", "r114_value"),
   ("r96_z", "r105_z"),
   ("r97_value", "r115_value"),
   ("r97_z", "r115_z"),
   ("r98_value", "r116_value"),
   ("r98_z", "r116_z"),
   ("r99_value", "r108_value"),
   ("r99_z", "r108_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_10", "candidate_vbmm_16"),
   ("candidate_vbmm_12", "candidate_vbmm_10"),
   ("candidate_vbmm_13", "candidate_vbmm_17"),
   ("candidate_vbmm_14", "candidate_vbmm_12"),
   ("candidate_vbmm_15", "candidate_vbmm_13"),
   ("candidate_vbmm_16", "candidate_vbmm_14"),
   ("candidate_vbmm_17", "candidate_vbmm_15"),
   ("candidate_vto_copy_30", "candidate_vto_copy_38"),
   ("candidate_vto_copy_31", "candidate_vto_copy_39"),
   ("candidate_vto_copy_38", "candidate_vto_copy_30"),
   ("candidate_vto_copy_39", "candidate_vto_copy_31")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_8", "candidate_vadd_9",
   "candidate_vbmm_12", "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vbmm_16",
   "candidate_vbmm_17", "candidate_vselect_backward", "candidate_vslice_backward", "candidate_vslice_backward_1",
   "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vslice_backward_4", "candidate_vslice_backward_5",
   "candidate_vsum_1", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_5"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.HeadReduceSource

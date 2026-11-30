import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.QueryInputReplay

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r185_value", "r228_value"),
   ("r185_z", "r228_z"),
   ("r186_value", "r229_value"),
   ("r186_z", "r229_z"),
   ("r187_value", "r230_value"),
   ("r187_z", "r230_z"),
   ("r188_value", "r231_value"),
   ("r188_z", "r231_z"),
   ("r189_lane", "r232_lane"),
   ("r189_value", "r232_value"),
   ("r189_z", "r232_z"),
   ("r190_value", "r233_value"),
   ("r190_z", "r233_z"),
   ("r191_value", "r234_value"),
   ("r191_z", "r234_z"),
   ("r192_value", "r235_value"),
   ("r192_z", "r235_z"),
   ("r193_value", "r236_value"),
   ("r193_z", "r236_z"),
   ("r194_value", "r237_value"),
   ("r194_z", "r237_z"),
   ("r195_value", "r238_value"),
   ("r195_z", "r238_z"),
   ("r196_value", "r239_value"),
   ("r196_z", "r239_z"),
   ("r197_value", "r240_value"),
   ("r197_z", "r240_z"),
   ("r198_value", "r241_value"),
   ("r198_z", "r241_z"),
   ("r199_col", "r242_col"),
   ("r199_lane", "r242_lane"),
   ("r199_left", "r242_left"),
   ("r199_right", "r242_right"),
   ("r199_row", "r242_row"),
   ("r199_value", "r242_value"),
   ("r200_value", "r243_value"),
   ("r200_z", "r243_z"),
   ("r228_value", "r185_value"),
   ("r228_z", "r185_z"),
   ("r229_value", "r186_value"),
   ("r229_z", "r186_z"),
   ("r230_value", "r187_value"),
   ("r230_z", "r187_z"),
   ("r231_value", "r188_value"),
   ("r231_z", "r188_z"),
   ("r232_lane", "r189_lane"),
   ("r232_value", "r189_value"),
   ("r232_z", "r189_z"),
   ("r233_value", "r190_value"),
   ("r233_z", "r190_z"),
   ("r234_value", "r191_value"),
   ("r234_z", "r191_z"),
   ("r235_value", "r192_value"),
   ("r235_z", "r192_z"),
   ("r236_value", "r193_value"),
   ("r236_z", "r193_z"),
   ("r237_value", "r194_value"),
   ("r237_z", "r194_z"),
   ("r238_value", "r195_value"),
   ("r238_z", "r195_z"),
   ("r239_value", "r196_value"),
   ("r239_z", "r196_z"),
   ("r240_value", "r197_value"),
   ("r240_z", "r197_z"),
   ("r241_value", "r198_value"),
   ("r241_z", "r198_z"),
   ("r242_col", "r199_col"),
   ("r242_lane", "r199_lane"),
   ("r242_left", "r199_left"),
   ("r242_right", "r199_right"),
   ("r242_row", "r199_row"),
   ("r242_value", "r199_value"),
   ("r243_value", "r200_value"),
   ("r243_z", "r200_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_23", "candidate_vadd_26"),
   ("candidate_vadd_24", "candidate_vadd_27"),
   ("candidate_vadd_26", "candidate_vadd_23"),
   ("candidate_vadd_27", "candidate_vadd_24"),
   ("candidate_vmm_11", "candidate_vmm_5"),
   ("candidate_vmm_12", "candidate_vmm_6"),
   ("candidate_vmm_13", "candidate_vmm_7"),
   ("candidate_vmm_5", "candidate_vmm_11"),
   ("candidate_vmm_6", "candidate_vmm_12"),
   ("candidate_vmm_7", "candidate_vmm_13"),
   ("candidate_vmul_42", "candidate_vmul_57"),
   ("candidate_vmul_43", "candidate_vmul_58"),
   ("candidate_vmul_44", "candidate_vmul_59"),
   ("candidate_vmul_45", "candidate_vmul_60"),
   ("candidate_vmul_46", "candidate_vmul_61"),
   ("candidate_vmul_47", "candidate_vmul_62"),
   ("candidate_vmul_48", "candidate_vmul_63"),
   ("candidate_vmul_57", "candidate_vmul_42"),
   ("candidate_vmul_58", "candidate_vmul_43"),
   ("candidate_vmul_59", "candidate_vmul_44"),
   ("candidate_vmul_60", "candidate_vmul_45"),
   ("candidate_vmul_61", "candidate_vmul_46"),
   ("candidate_vmul_62", "candidate_vmul_47"),
   ("candidate_vmul_63", "candidate_vmul_48"),
   ("candidate_vsum_3", "candidate_vsum_6"),
   ("candidate_vsum_6", "candidate_vsum_3"),
   ("candidate_vto_copy_42", "candidate_vto_copy_72"),
   ("candidate_vto_copy_43", "candidate_vto_copy_73"),
   ("candidate_vto_copy_72", "candidate_vto_copy_42"),
   ("candidate_vto_copy_73", "candidate_vto_copy_43")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_26", "candidate_vadd_27", "candidate_vdiv_2", "candidate_vmm_11",
   "candidate_vmm_12", "candidate_vmm_13", "candidate_vmul_57", "candidate_vmul_58",
   "candidate_vmul_59", "candidate_vmul_60", "candidate_vmul_61", "candidate_vmul_62",
   "candidate_vmul_63", "candidate_vpow_6", "candidate_vpow_7", "candidate_vrsqrt",
   "candidate_vsum_6", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_18",
   "candidate_vto_copy_72", "candidate_vto_copy_73", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.QueryInputReplay

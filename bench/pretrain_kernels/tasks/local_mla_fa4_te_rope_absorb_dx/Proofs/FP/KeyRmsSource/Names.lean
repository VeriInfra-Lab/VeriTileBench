import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyRmsSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r160_value", "r163_value"),
   ("r160_z", "r163_z"),
   ("r161_value", "r164_value"),
   ("r161_z", "r164_z"),
   ("r162_value", "r165_value"),
   ("r162_z", "r165_z"),
   ("r163_value", "r166_value"),
   ("r163_z", "r166_z"),
   ("r164_lane", "r167_lane"),
   ("r164_value", "r167_value"),
   ("r164_z", "r167_z"),
   ("r165_value", "r168_value"),
   ("r165_z", "r168_z"),
   ("r166_value", "r169_value"),
   ("r166_z", "r169_z"),
   ("r167_lane", "r164_lane"),
   ("r167_value", "r170_value"),
   ("r167_z", "r170_z"),
   ("r168_value", "r171_value"),
   ("r168_z", "r171_z"),
   ("r169_value", "r172_value"),
   ("r169_z", "r172_z"),
   ("r170_value", "r173_value"),
   ("r170_z", "r173_z"),
   ("r171_value", "r174_value"),
   ("r171_z", "r174_z"),
   ("r172_value", "r175_value"),
   ("r172_z", "r175_z"),
   ("r173_value", "r176_value"),
   ("r173_z", "r176_z"),
   ("r174_value", "r162_value"),
   ("r174_z", "r162_z"),
   ("r175_value", "r160_value"),
   ("r175_z", "r160_z"),
   ("r176_value", "r161_value"),
   ("r176_z", "r161_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_19", "candidate_vadd_21"),
   ("candidate_vadd_21", "candidate_vadd_19"),
   ("candidate_vdiv", "candidate_vdiv_3"),
   ("candidate_vdiv_3", "candidate_vdiv"),
   ("candidate_vpow_3", "candidate_vpow_6"),
   ("candidate_vpow_4", "candidate_vpow_7"),
   ("candidate_vpow_6", "candidate_vpow_3"),
   ("candidate_vpow_7", "candidate_vpow_4"),
   ("candidate_vto_copy_18", "candidate_vto_copy_22"),
   ("candidate_vto_copy_22", "candidate_vto_copy_18"),
   ("candidate_vto_copy_52", "candidate_vto_copy_60"),
   ("candidate_vto_copy_53", "candidate_vto_copy_61"),
   ("candidate_vto_copy_60", "candidate_vto_copy_52"),
   ("candidate_vto_copy_61", "candidate_vto_copy_53")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vadd_21", "candidate_vdiv", "candidate_vmul_41",
   "candidate_vmul_42", "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45",
   "candidate_vmul_46", "candidate_vmul_47", "candidate_vpow_3", "candidate_vpow_4",
   "candidate_vrsqrt_1", "candidate_vsum_4", "candidate_vto_copy_18", "candidate_vto_copy_4",
   "candidate_vto_copy_52", "candidate_vto_copy_53"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyRmsSource

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.KeyNormalizeSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r129_value", "r144_value"),
   ("r129_z", "r144_z"),
   ("r130_value", "r145_value"),
   ("r130_z", "r145_z"),
   ("r131_value", "r143_value"),
   ("r131_z", "r143_z"),
   ("r132_value", "r129_value"),
   ("r132_z", "r129_z"),
   ("r133_lane", "r136_lane"),
   ("r133_value", "r130_value"),
   ("r133_z", "r130_z"),
   ("r134_value", "r131_value"),
   ("r134_z", "r131_z"),
   ("r135_value", "r132_value"),
   ("r135_z", "r132_z"),
   ("r136_lane", "r133_lane"),
   ("r136_value", "r133_value"),
   ("r136_z", "r133_z"),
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
   ("r144_value", "r141_value"),
   ("r144_z", "r141_z"),
   ("r145_value", "r142_value"),
   ("r145_z", "r142_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_16", "candidate_vadd_18"),
   ("candidate_vadd_18", "candidate_vadd_16"),
   ("candidate_vdiv", "candidate_vdiv_3"),
   ("candidate_vdiv_3", "candidate_vdiv"),
   ("candidate_vpow_3", "candidate_vpow_6"),
   ("candidate_vpow_4", "candidate_vpow_7"),
   ("candidate_vpow_6", "candidate_vpow_3"),
   ("candidate_vpow_7", "candidate_vpow_4"),
   ("candidate_vto_copy_18", "candidate_vto_copy_22"),
   ("candidate_vto_copy_22", "candidate_vto_copy_18"),
   ("candidate_vto_copy_32", "candidate_vto_copy_40"),
   ("candidate_vto_copy_33", "candidate_vto_copy_41"),
   ("candidate_vto_copy_40", "candidate_vto_copy_32"),
   ("candidate_vto_copy_41", "candidate_vto_copy_33")]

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
  ["candidate_vadd_16", "candidate_vdiv_3", "candidate_vmul_31", "candidate_vmul_32",
   "candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_35", "candidate_vmul_36",
   "candidate_vmul_37", "candidate_vpow_6", "candidate_vpow_7", "candidate_vrsqrt_1",
   "candidate_vselect_backward", "candidate_vsum_2", "candidate_vto_copy_22", "candidate_vto_copy_4",
   "candidate_vto_copy_40", "candidate_vto_copy_41"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.KeyNormalizeSource

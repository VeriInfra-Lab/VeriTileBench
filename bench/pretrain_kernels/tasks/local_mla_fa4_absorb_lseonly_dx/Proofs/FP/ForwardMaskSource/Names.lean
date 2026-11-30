import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardMaskSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r56_value", "r71_value"),
   ("r56_z", "r71_z"),
   ("r57_value", "r72_value"),
   ("r57_z", "r72_z"),
   ("r58_value", "r73_value"),
   ("r58_z", "r73_z"),
   ("r59_value", "r74_value"),
   ("r59_z", "r74_z"),
   ("r60_value", "r75_value"),
   ("r60_z", "r75_z"),
   ("r61_value", "r76_value"),
   ("r61_z", "r76_z"),
   ("r71_value", "r56_value"),
   ("r71_z", "r56_z"),
   ("r72_value", "r57_value"),
   ("r72_z", "r57_z"),
   ("r73_value", "r58_value"),
   ("r73_z", "r58_z"),
   ("r74_value", "r59_value"),
   ("r74_z", "r59_z"),
   ("r75_value", "r60_value"),
   ("r75_z", "r60_z"),
   ("r76_value", "r61_value"),
   ("r76_z", "r61_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_6", "candidate_vadd_8"),
   ("candidate_vadd_7", "candidate_vadd_9"),
   ("candidate_vadd_8", "candidate_vadd_6"),
   ("candidate_vadd_9", "candidate_vadd_7"),
   ("candidate_vbmm_1", "candidate_vbmm_2"),
   ("candidate_vbmm_2", "candidate_vbmm_1"),
   ("candidate_vgt", "candidate_vgt_1"),
   ("candidate_vgt_1", "candidate_vgt"),
   ("candidate_vmasked_fill_2", "candidate_vmasked_fill_3"),
   ("candidate_vmasked_fill_3", "candidate_vmasked_fill_2"),
   ("candidate_vmm_3", "candidate_vmm_5"),
   ("candidate_vmm_5", "candidate_vmm_3"),
   ("candidate_vmul_19", "candidate_vmul_20"),
   ("candidate_vmul_20", "candidate_vmul_19"),
   ("candidate_vsub_2", "candidate_vsub_3"),
   ("candidate_vsub_3", "candidate_vsub_2")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_fwd.WitnessInput.bounds
abbrev limits := local_mla_fa4_absorb_fwd.WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_6", "candidate_vadd_7", "candidate_vbmm_1", "candidate_vgt",
   "candidate_vmasked_fill_2", "candidate_vmm_3", "candidate_vmul_19", "candidate_vsub_2"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardMaskSource

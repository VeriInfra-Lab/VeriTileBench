import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r85_col", "r91_col"),
   ("r85_lane", "r91_lane"),
   ("r85_left", "r91_left"),
   ("r85_right", "r91_right"),
   ("r85_row", "r91_row"),
   ("r85_value", "r91_value"),
   ("r86_col", "r92_col"),
   ("r86_group", "r92_group"),
   ("r86_lane", "r92_lane"),
   ("r86_left", "r92_left"),
   ("r86_right", "r92_right"),
   ("r86_row", "r92_row"),
   ("r86_value", "r92_value"),
   ("r87_col", "r93_col"),
   ("r87_group", "r93_group"),
   ("r87_lane", "r93_lane"),
   ("r87_left", "r93_left"),
   ("r87_right", "r93_right"),
   ("r87_row", "r93_row"),
   ("r87_value", "r93_value"),
   ("r88_value", "r94_value"),
   ("r88_z", "r94_z"),
   ("r89_value", "r95_value"),
   ("r89_z", "r95_z"),
   ("r91_col", "r85_col"),
   ("r91_lane", "r85_lane"),
   ("r91_left", "r85_left"),
   ("r91_right", "r85_right"),
   ("r91_row", "r85_row"),
   ("r91_value", "r85_value"),
   ("r92_col", "r86_col"),
   ("r92_group", "r86_group"),
   ("r92_lane", "r86_lane"),
   ("r92_left", "r86_left"),
   ("r92_right", "r86_right"),
   ("r92_row", "r86_row"),
   ("r92_value", "r86_value"),
   ("r93_col", "r87_col"),
   ("r93_group", "r87_group"),
   ("r93_lane", "r87_lane"),
   ("r93_left", "r87_left"),
   ("r93_right", "r87_right"),
   ("r93_row", "r87_row"),
   ("r93_value", "r87_value"),
   ("r94_value", "r88_value"),
   ("r94_z", "r88_z"),
   ("r95_value", "r89_value"),
   ("r95_z", "r89_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vcat_4", "candidate_vcat_6"),
   ("candidate_vcat_5", "candidate_vcat_7"),
   ("candidate_vcat_6", "candidate_vcat_4"),
   ("candidate_vcat_7", "candidate_vcat_5"),
   ("candidate_vto_copy_19", "candidate_vto_copy_21"),
   ("candidate_vto_copy_21", "candidate_vto_copy_19")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_reuse_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_reuse_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_4", "candidate_vbmm_5", "candidate_vcat", "candidate_vcat_1",
   "candidate_vcat_4", "candidate_vcat_5", "candidate_vmm_1", "candidate_vmm_8",
   "candidate_vto_copy_19", "candidate_vto_copy_5", "candidate_vto_copy_6", "input1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateProjectionSource

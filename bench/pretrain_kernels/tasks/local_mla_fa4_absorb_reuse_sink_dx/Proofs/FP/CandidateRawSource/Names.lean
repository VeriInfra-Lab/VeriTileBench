import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateRawSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r16_col", "r18_col"),
   ("r16_lane", "r18_lane"),
   ("r16_left", "r18_left"),
   ("r16_right", "r18_right"),
   ("r16_row", "r18_row"),
   ("r16_value", "r18_value"),
   ("r17_value", "r19_value"),
   ("r17_z", "r19_z"),
   ("r18_col", "r16_col"),
   ("r18_lane", "r16_lane"),
   ("r18_left", "r16_left"),
   ("r18_right", "r16_right"),
   ("r18_row", "r16_row"),
   ("r18_value", "r20_value"),
   ("r18_z", "r20_z"),
   ("r19_lane", "r21_lane"),
   ("r19_value", "r21_value"),
   ("r19_z", "r21_z"),
   ("r20_value", "r22_value"),
   ("r20_z", "r22_z"),
   ("r21_lane", "r19_lane"),
   ("r21_value", "r23_value"),
   ("r21_z", "r23_z"),
   ("r22_value", "r24_value"),
   ("r22_z", "r24_z"),
   ("r23_value", "r25_value"),
   ("r23_z", "r25_z"),
   ("r24_value", "r26_value"),
   ("r24_z", "r26_z"),
   ("r25_col", "r27_col"),
   ("r25_lane", "r27_lane"),
   ("r25_left", "r27_left"),
   ("r25_right", "r27_right"),
   ("r25_row", "r27_row"),
   ("r25_value", "r27_value"),
   ("r25_z", "r17_z"),
   ("r26_col", "r28_col"),
   ("r26_lane", "r28_lane"),
   ("r26_left", "r28_left"),
   ("r26_right", "r28_right"),
   ("r26_row", "r28_row"),
   ("r26_value", "r28_value"),
   ("r26_z", "r18_z"),
   ("r27_col", "r25_col"),
   ("r27_lane", "r25_lane"),
   ("r27_left", "r25_left"),
   ("r27_right", "r25_right"),
   ("r27_row", "r25_row"),
   ("r27_value", "r17_value"),
   ("r28_col", "r26_col"),
   ("r28_lane", "r26_lane"),
   ("r28_left", "r26_left"),
   ("r28_right", "r26_right"),
   ("r28_row", "r26_row"),
   ("r28_value", "r16_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vmul_7", "candidate_vmul_8"),
   ("candidate_vmul_8", "candidate_vmul_9"),
   ("candidate_vmul_9", "candidate_vmul_7"),
   ("candidate_vto_copy_16", "candidate_vto_copy_18"),
   ("candidate_vto_copy_17", "candidate_vto_copy_19"),
   ("candidate_vto_copy_18", "candidate_vto_copy_16"),
   ("candidate_vto_copy_19", "candidate_vto_copy_17")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_fwd.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_2", "candidate_vmean", "candidate_vmm", "candidate_vmm_1",
   "candidate_vmm_2", "candidate_vmul_7", "candidate_vmul_8", "candidate_vpow_1",
   "candidate_vrsqrt", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_16",
   "candidate_vto_copy_17", "candidate_vto_copy_2", "candidate_vto_copy_3", "input0"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateRawSource

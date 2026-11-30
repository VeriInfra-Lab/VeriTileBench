import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateAttentionValueSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r62_lane", "r71_lane"),
   ("r62_maximum", "r71_maximum"),
   ("r62_row_values", "r71_row_values"),
   ("r62_total", "r71_total"),
   ("r62_value", "r71_value"),
   ("r62_weights", "r71_weights"),
   ("r62_z", "r71_z"),
   ("r63_value", "r72_value"),
   ("r63_z", "r72_z"),
   ("r64_col", "r73_col"),
   ("r64_group", "r73_group"),
   ("r64_lane", "r73_lane"),
   ("r64_left", "r73_left"),
   ("r64_right", "r73_right"),
   ("r64_row", "r73_row"),
   ("r64_value", "r73_value"),
   ("r65_lane", "r74_lane"),
   ("r65_maximum", "r74_maximum"),
   ("r65_row_values", "r74_row_values"),
   ("r65_total", "r74_total"),
   ("r65_value", "r74_value"),
   ("r65_weights", "r74_weights"),
   ("r65_z", "r74_z"),
   ("r71_lane", "r62_lane"),
   ("r71_maximum", "r62_maximum"),
   ("r71_row_values", "r62_row_values"),
   ("r71_total", "r62_total"),
   ("r71_value", "r62_value"),
   ("r71_weights", "r62_weights"),
   ("r71_z", "r62_z"),
   ("r72_value", "r63_value"),
   ("r72_z", "r63_z"),
   ("r73_col", "r64_col"),
   ("r73_group", "r64_group"),
   ("r73_lane", "r64_lane"),
   ("r73_left", "r64_left"),
   ("r73_right", "r64_right"),
   ("r73_row", "r64_row"),
   ("r73_value", "r64_value"),
   ("r74_lane", "r83_lane"),
   ("r74_maximum", "r83_maximum"),
   ("r74_row_values", "r83_row_values"),
   ("r74_total", "r83_total"),
   ("r74_value", "r83_value"),
   ("r74_weights", "r83_weights"),
   ("r74_z", "r83_z"),
   ("r75_value", "r84_value"),
   ("r75_z", "r84_z"),
   ("r76_col", "r85_col"),
   ("r76_group", "r85_group"),
   ("r76_lane", "r85_lane"),
   ("r76_left", "r85_left"),
   ("r76_right", "r85_right"),
   ("r76_row", "r85_row"),
   ("r76_value", "r85_value"),
   ("r77_lane", "r86_lane"),
   ("r77_maximum", "r86_maximum"),
   ("r77_row_values", "r86_row_values"),
   ("r77_total", "r86_total"),
   ("r77_value", "r86_value"),
   ("r77_weights", "r86_weights"),
   ("r77_z", "r86_z"),
   ("r78_value", "r87_value"),
   ("r78_z", "r87_z"),
   ("r79_value", "r88_value"),
   ("r79_z", "r88_z"),
   ("r83_lane", "r65_lane"),
   ("r83_maximum", "r65_maximum"),
   ("r83_row_values", "r65_row_values"),
   ("r83_total", "r65_total"),
   ("r83_value", "r65_value"),
   ("r83_weights", "r65_weights"),
   ("r83_z", "r65_z"),
   ("r84_value", "r75_value"),
   ("r84_z", "r75_z"),
   ("r85_col", "r76_col"),
   ("r85_group", "r76_group"),
   ("r85_lane", "r76_lane"),
   ("r85_left", "r76_left"),
   ("r85_right", "r76_right"),
   ("r85_row", "r76_row"),
   ("r85_value", "r76_value"),
   ("r86_lane", "r77_lane"),
   ("r86_maximum", "r77_maximum"),
   ("r86_row_values", "r77_row_values"),
   ("r86_total", "r77_total"),
   ("r86_value", "r77_value"),
   ("r86_weights", "r77_weights"),
   ("r86_z", "r77_z"),
   ("r87_value", "r78_value"),
   ("r87_z", "r78_z"),
   ("r88_value", "r79_value"),
   ("r88_z", "r79_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_11", "candidate_vbmm_5"),
   ("candidate_vbmm_5", "candidate_vbmm_7"),
   ("candidate_vbmm_7", "candidate_vbmm_9"),
   ("candidate_vbmm_9", "candidate_vbmm_11"),
   ("candidate_vto_copy_32", "candidate_vto_copy_40"),
   ("candidate_vto_copy_35", "candidate_vto_copy_43"),
   ("candidate_vto_copy_40", "candidate_vto_copy_32"),
   ("candidate_vto_copy_43", "candidate_vto_copy_35")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_5", "candidate_vbmm_7", "candidate_vbmm_9", "candidate_vcat_5",
   "candidate_vcat_6", "candidate_vlogsumexp_2", "candidate_vlogsumexp_3", "candidate_vmasked_fill_4",
   "candidate_vmasked_fill_5", "candidate_vsoftmax_2", "candidate_vsoftmax_3", "candidate_vto_copy_32",
   "candidate_vto_copy_35"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateAttentionValueSource

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientScoresSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

abbrev former := local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds
abbrev limits := WitnessBounds.bounds
abbrev donor := local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
abbrev body := Kernels.candidate.surfaceBody
abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

private theorem donor_partition : slice donor 294 13 ++ slice donor 307 13 = slice donor 294 26 := rfl

private theorem join {names : Renaming} {a b c d x y : List ComputeStmt}
    (head : ProgramCorrespondence names a c) (tail : ProgramCorrespondence names b d)
    (left : a ++ b = x) (right : c ++ d = y) :
    ProgramCorrespondence names x y := by
  cases left
  cases right
  induction head with
  | empty => exact tail
  | cons related _ step => exact .cons related step

namespace First

def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r57_row", "r85_row"),
     ("r57_col", "r85_col"),
     ("r57_lane", "r85_lane"),
     ("r57_group", "r85_group"),
     ("r57_left", "r85_left"),
     ("r57_right", "r85_right"),
     ("r57_value", "r85_value"),
     ("r58_z", "r86_z"),
     ("r58_value", "r86_value"),
     ("r59_z", "r87_z"),
     ("r59_value", "r87_value"),
     ("r60_z", "r88_z"),
     ("r60_value", "r88_value"),
     ("r61_z", "r89_z"),
     ("r61_value", "r89_value"),
     ("r62_z", "r90_z"),
     ("r62_value", "r90_value")]
  let regions : List (RegionName × RegionName) :=
    [("candidate_vto_copy_22", "candidate_vto_copy_36"),
     ("candidate_vto_copy_23", "candidate_vto_copy_37"),
     ("candidate_vbmm_2", "candidate_vbmm_10"),
     ("candidate_vmul_20", "candidate_vmul_23"),
     ("candidate_vadd_6", "candidate_vadd_12"),
     ("candidate_vsub_2", "candidate_vsub_6"),
     ("candidate_vgt", "candidate_vgt_4"),
     ("candidate_vmasked_fill_2", "candidate_vmasked_fill_6")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    regions.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vbmm_2", "candidate_vmul_20", "candidate_vadd_6", "candidate_vsub_2", "candidate_vgt", "candidate_vmasked_fill_2"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have exactPorts : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp exactPorts r present)

private theorem source0 :
    ProgramCorrespondence names (slice donor 294 13) (slice body 451 13) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 294 13) := by
  prove_bound_transfer capacity

private theorem source13 :
    ProgramCorrespondence names (slice donor 307 13) (slice body 464 13) := by
  prove_reduction_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 307 13) := by
  prove_bound_transfer capacity

private theorem correspondence : ProgramCorrespondence names (slice donor 294 26) (slice body 451 26) :=
  join (source0) (source13) (by rfl) (by rfl)

private theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 294 26) :=
  donor_partition ▸ append (bounds0 M) (bounds13 M)

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 294 26) (relabel names.symm s) t) :
    Trace M limits (slice body 451 26) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end First

namespace Second

def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r57_row", "r111_row"),
     ("r57_col", "r111_col"),
     ("r57_lane", "r111_lane"),
     ("r57_group", "r111_group"),
     ("r57_left", "r111_left"),
     ("r57_right", "r111_right"),
     ("r57_value", "r111_value"),
     ("r58_z", "r112_z"),
     ("r58_value", "r112_value"),
     ("r59_z", "r113_z"),
     ("r59_value", "r113_value"),
     ("r60_z", "r114_z"),
     ("r60_value", "r114_value"),
     ("r61_z", "r115_z"),
     ("r61_value", "r115_value"),
     ("r62_z", "r116_z"),
     ("r62_value", "r116_value")]
  let regions : List (RegionName × RegionName) :=
    [("candidate_vto_copy_22", "candidate_vto_copy_44"),
     ("candidate_vto_copy_23", "candidate_vto_copy_45"),
     ("candidate_vbmm_2", "candidate_vbmm_15"),
     ("candidate_vmul_20", "candidate_vmul_28"),
     ("candidate_vadd_6", "candidate_vadd_13"),
     ("candidate_vsub_2", "candidate_vsub_9"),
     ("candidate_vgt", "candidate_vgt_5"),
     ("candidate_vmasked_fill_2", "candidate_vmasked_fill_7")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    regions.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vbmm_2", "candidate_vmul_20", "candidate_vadd_6", "candidate_vsub_2", "candidate_vgt", "candidate_vmasked_fill_2"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have exactPorts : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp exactPorts r present)

private theorem source0 :
    ProgramCorrespondence names (slice donor 294 13) (slice body 574 13) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 294 13) := by
  prove_bound_transfer capacity

private theorem source13 :
    ProgramCorrespondence names (slice donor 307 13) (slice body 587 13) := by
  prove_reduction_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 307 13) := by
  prove_bound_transfer capacity

private theorem correspondence : ProgramCorrespondence names (slice donor 294 26) (slice body 574 26) :=
  join (source0) (source13) (by rfl) (by rfl)

private theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 294 26) :=
  donor_partition ▸ append (bounds0 M) (bounds13 M)

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 294 26) (relabel names.symm s) t) :
    Trace M limits (slice body 574 26) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientScoresSource

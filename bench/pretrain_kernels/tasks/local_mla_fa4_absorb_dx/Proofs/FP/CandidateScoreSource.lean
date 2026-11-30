import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateScoreSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
abbrev limits := WitnessBounds.bounds
abbrev donor := local_mla_fa4_absorb_sink_dsink.SourceLayout.candidate
abbrev body := Kernels.candidate.surfaceBody
abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

namespace First

def names : Renaming :=
  let regs : List (RegName × RegName) :=
    [("r54_z", "r52_z"),
     ("r54_value", "r52_value"),
     ("r55_z", "r53_z"),
     ("r55_value", "r53_value"),
     ("r56_z", "r54_z"),
     ("r56_value", "r54_value"),
     ("r57_z", "r55_z"),
     ("r57_value", "r55_value"),
     ("r58_row", "r56_row"),
     ("r58_col", "r56_col"),
     ("r58_lane", "r56_lane"),
     ("r58_group", "r56_group"),
     ("r58_left", "r56_left"),
     ("r58_right", "r56_right"),
     ("r58_value", "r56_value"),
     ("r59_z", "r57_z"),
     ("r59_value", "r57_value"),
     ("r60_z", "r58_z"),
     ("r60_value", "r58_value"),
     ("r61_z", "r59_z"),
     ("r61_value", "r59_value"),
     ("r62_z", "r60_z"),
     ("r62_value", "r60_value"),
     ("r63_z", "r61_z"),
     ("r63_value", "r61_value")]
  let regions : List (RegionName × RegionName) := [("candidate_vcat_5", "candidate_vcat_3"), ("candidate_vcat_6", "candidate_vcat_4"), ("candidate_vto_copy_35", "candidate_vto_copy_30"), ("candidate_vto_copy_36", "candidate_vto_copy_31"), ("candidate_vmul_22", "candidate_vmul_21")]
  ⟨regs.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _), (regions.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _))⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 282 46) (slice body 272 46) := by
  prove_reduction_correspondence

private def ports : List RegionName := ["candidate_vmm_1", "candidate_vcat", "candidate_vcat_5", "candidate_vbmm_4", "candidate_vcat_1", "candidate_vcat_6", "candidate_vto_copy_35", "candidate_vto_copy_36", "candidate_vbmm_6", "candidate_vmul_22", "candidate_vadd_10", "candidate_vsub_4", "candidate_vgt_2", "candidate_vmasked_fill_4"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 282 46) := by
  prove_bound_transfer capacity

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 282 46) (relabel names.symm s) t) :
    Trace M limits (slice body 272 46) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end First

namespace Second

def names : Renaming :=
  let regs : List (RegName × RegName) :=
    [("r70_z", "r66_z"),
     ("r70_value", "r66_value"),
     ("r71_z", "r67_z"),
     ("r71_value", "r67_value"),
     ("r72_row", "r68_row"),
     ("r72_col", "r68_col"),
     ("r72_lane", "r68_lane"),
     ("r72_group", "r68_group"),
     ("r72_left", "r68_left"),
     ("r72_right", "r68_right"),
     ("r72_value", "r68_value"),
     ("r73_z", "r69_z"),
     ("r73_value", "r69_value"),
     ("r74_z", "r70_z"),
     ("r74_value", "r70_value"),
     ("r75_z", "r71_z"),
     ("r75_value", "r71_value"),
     ("r76_z", "r72_z"),
     ("r76_value", "r72_value"),
     ("r77_z", "r73_z"),
     ("r77_value", "r73_value")]
  let regions : List (RegionName × RegionName) := [("candidate_vcat_5", "candidate_vcat_3"), ("candidate_vto_copy_39", "candidate_vto_copy_33"), ("candidate_vcat_6", "candidate_vcat_4"), ("candidate_vto_copy_40", "candidate_vto_copy_34"), ("candidate_vmul_23", "candidate_vmul_22")]
  ⟨regs.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _), (regions.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _))⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 369 36) (slice body 349 36) := by
  prove_reduction_correspondence

private def ports : List RegionName := ["candidate_vcat_5", "candidate_vto_copy_39", "candidate_vcat_6", "candidate_vto_copy_40", "candidate_vbmm_8", "candidate_vmul_23", "candidate_vadd_11", "candidate_vsub_5", "candidate_vgt_3", "candidate_vmasked_fill_5"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 369 36) := by
  prove_bound_transfer capacity

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 369 36) (relabel names.symm s) t) :
    Trace M limits (slice body 349 36) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end Second

namespace Joined

def names : Renaming :=
  let regs : List (RegName × RegName) :=
    [("r84_z", "r78_z"),
     ("r84_value", "r78_value"),
     ("r85_z", "r79_z"),
     ("r85_value", "r79_value")]
  let regions : List (RegionName × RegionName) := [("candidate_vcat_9", "candidate_vcat_5"), ("candidate_vcat_10", "candidate_vcat_6")]
  ⟨regs.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _), (regions.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _))⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 446 10) (slice body 416 10) := by
  prove_reduction_correspondence

private def ports : List RegionName := ["candidate_vbmm_7", "candidate_vbmm_9", "candidate_vcat_9", "candidate_vlogsumexp_2", "candidate_vlogsumexp_3", "candidate_vcat_10"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 446 10) := by
  prove_bound_transfer capacity

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 446 10) (relabel names.symm s) t) :
    Trace M limits (slice body 416 10) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end Joined

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateScoreSource

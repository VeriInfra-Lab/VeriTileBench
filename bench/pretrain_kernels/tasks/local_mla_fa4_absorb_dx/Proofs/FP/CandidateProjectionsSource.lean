import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateProjectionsSource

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

namespace Upstream

def names : Renaming :=
  let regs : List (RegName × RegName) :=
    [("r51_row", "r49_row"),
     ("r51_col", "r49_col"),
     ("r51_lane", "r49_lane"),
     ("r51_left", "r49_left"),
     ("r51_right", "r49_right"),
     ("r51_value", "r49_value")]
  ⟨regs.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _), Equiv.refl _⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 266 8) (slice body 256 8) := by
  prove_reduction_correspondence

private def ports : List RegionName := ["input1", "candidate_vto_copy_6", "candidate_vmm_8"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 266 8) := by
  prove_bound_transfer capacity

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 266 8) (relabel names.symm s) t) :
    Trace M limits (slice body 256 8) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end Upstream

namespace Key

def names : Renaming :=
  let regs : List (RegName × RegName) :=
    [("r52_row", "r50_row"),
     ("r52_col", "r50_col"),
     ("r52_lane", "r50_lane"),
     ("r52_group", "r50_group"),
     ("r52_left", "r50_left"),
     ("r52_right", "r50_right"),
     ("r52_value", "r50_value")]
  ⟨regs.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _), Equiv.swap "candidate_vto_copy_22" "candidate_vto_copy_19"⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 274 4) (slice body 264 4) := by
  prove_reduction_correspondence

private def ports : List RegionName := ["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_4"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 274 4) := by
  prove_bound_transfer capacity

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 274 4) (relabel names.symm s) t) :
    Trace M limits (slice body 264 4) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end Key

namespace Value

def names : Renaming :=
  let regs : List (RegName × RegName) :=
    [("r53_row", "r51_row"),
     ("r53_col", "r51_col"),
     ("r53_lane", "r51_lane"),
     ("r53_group", "r51_group"),
     ("r53_left", "r51_left"),
     ("r53_right", "r51_right"),
     ("r53_value", "r51_value")]
  ⟨regs.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _), Equiv.swap "candidate_vto_copy_22" "candidate_vto_copy_19"⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 278 4) (slice body 268 4) := by
  prove_reduction_correspondence

private def ports : List RegionName := ["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_5"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 278 4) := by
  prove_bound_transfer capacity

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 278 4) (relabel names.symm s) t) :
    Trace M limits (slice body 268 4) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean transfer
end Value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateProjectionsSource

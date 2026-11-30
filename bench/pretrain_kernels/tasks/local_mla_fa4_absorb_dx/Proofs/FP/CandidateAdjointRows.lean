import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateAdjointRows

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreSource (body donor limits slice)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 4500000
attribute [local irreducible] Transfers

private abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev Zeros (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => fp zero32)

namespace First

private def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r88_z", "r93_z"),
     ("r88_value", "r93_value"),
     ("r89_z", "r94_z"),
     ("r89_lane", "r94_lane"),
     ("r89_value", "r94_value")]
  let storage : List (RegionName × RegionName) :=
    [("candidate_vto_copy_46", "candidate_vto_copy_39"),
     ("candidate_vto_copy_47", "candidate_vto_copy_40"),
     ("candidate_vmul_25", "candidate_vmul_24")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    storage.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 466 11) (slice body 487 11) := by
  prove_reduction_correspondence

private def ports : List RegionName :=
  ["candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vmul_25", "candidate_vsum_1"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have matched : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matched r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 466 11) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (gradient : Zeros s "candidate_vto_copy_39" 131072) (value : Zeros s "candidate_vto_copy_40" 131072) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice body 487 11) s t ∧
      Zeros t "candidate_vsum_1" 1024 := by
  let seed := relabel names.symm s
  have grad : Zeros seed "candidate_vto_copy_46" 131072 :=
    source_memory (names := names) (source := "candidate_vto_copy_46") (by decide +kernel) gradient
  have vals : Zeros seed "candidate_vto_copy_47" 131072 :=
    source_memory (names := names) (source := "candidate_vto_copy_47") (by decide +kernel) value
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_sink_dsink.CandidateGradientReduction.value_gradients_from_casts
    rest .first seed grad vals
  let M := CandidateScores.backend rest
  exact ⟨relabel names t, correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe),
    target_memory (names := names) (source := "candidate_vsum_1") (by decide +kernel) words⟩

#axiomsClean execute
end First

namespace Second

private def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r88_z", "r119_z"),
     ("r88_value", "r119_value"),
     ("r89_z", "r120_z"),
     ("r89_lane", "r120_lane"),
     ("r89_value", "r120_value")]
  let storage : List (RegionName × RegionName) :=
    [("candidate_vto_copy_46", "candidate_vto_copy_47"),
     ("candidate_vto_copy_46", "candidate_vto_copy_48"),
     ("candidate_vmul_25", "candidate_vmul_29"),
     ("candidate_vsum_1", "candidate_vsum_2")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    storage.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private theorem correspondence :
    ProgramCorrespondence names (slice donor 466 11) (slice body 610 11) := by
  prove_reduction_correspondence

private def ports : List RegionName :=
  ["candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vmul_25", "candidate_vsum_1"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have matched : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matched r present)

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 466 11) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (gradient : Zeros s "candidate_vto_copy_47" 131072) (value : Zeros s "candidate_vto_copy_48" 131072) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice body 610 11) s t ∧
      Zeros t "candidate_vsum_2" 1024 := by
  let seed := relabel names.symm s
  have grad : Zeros seed "candidate_vto_copy_46" 131072 :=
    source_memory (names := names) (source := "candidate_vto_copy_46") (by decide +kernel) gradient
  have vals : Zeros seed "candidate_vto_copy_47" 131072 :=
    source_memory (names := names) (source := "candidate_vto_copy_47") (by decide +kernel) value
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_sink_dsink.CandidateGradientReduction.value_gradients_from_casts
    rest .first seed grad vals
  let M := CandidateScores.backend rest
  exact ⟨relabel names t, correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe),
    target_memory (names := names) (source := "candidate_vsum_1") (by decide +kernel) words⟩

#axiomsClean execute
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateAdjointRows

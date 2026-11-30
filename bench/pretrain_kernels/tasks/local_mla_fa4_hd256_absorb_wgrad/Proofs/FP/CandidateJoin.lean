import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateLogNormalizer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateScoreTransport

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateJoin

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell values normalizers)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource (targetBody limits slice)
open CandidateScoreTransport (dsinkBody dsinkBounds)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 4600000
attribute [local irreducible] Transfers

private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth (withLog rest))

private def registers : List (RegName × RegName) :=
  [("r84_z", "r78_z"), ("r84_value", "r78_value"), ("r85_z", "r79_z"), ("r85_value", "r79_value")]

private def regions : List (RegionName × RegionName) :=
  [("candidate_vcat_9", "candidate_vcat_5"), ("candidate_vcat_10", "candidate_vcat_6")]

private def names : Renaming :=
  ⟨registers.foldl (fun perm p => perm.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regions.foldl (fun perm p => perm.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_7", "candidate_vbmm_9", "candidate_vcat_9", "candidate_vcat_10",
   "candidate_vlogsumexp_2", "candidate_vlogsumexp_3"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    dsinkBounds r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (dsinkBounds p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem source : ProgramCorrespondence names (slice dsinkBody 446 10) (slice targetBody 416 10) := by
  prove_reduction_correspondence

private theorem bounded (M : Algebra Word) :
    Transfers M dsinkBounds (sourceBounds names limits) (slice dsinkBody 446 10) := by
  prove_bound_transfer capacity

private theorem layout : slice dsinkBody 446 5 ++ slice dsinkBody 451 5 = slice dsinkBody 446 10 := rfl

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {region : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M dsinkBounds code s t) (frame : code.all (avoids region) = Bool.true)
    (known : MemoryAs s region n word) : MemoryAs t region n word :=
  fun i fit => (preserved M region i code frame s t ran.ran).trans (known i fit)

abbrev Values (s : State Word) := MemoryAs s "candidate_vcat_5" 524288 (fun _ => bf plus16)
abbrev Normalizers (s : State Word) := MemoryAs s "candidate_vcat_6" 2048 (fun i => lseCell (i / 8))

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vbmm_7" 262144 (fun _ => bf plus16))
    (second : MemoryAs s "candidate_vbmm_9" 262144 (fun _ => bf plus16))
    (firstLSE : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell)
    (secondLSE : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell) :
    ∃ t, Trace (backend rest) limits (slice targetBody 416 10) s t ∧ Values t ∧ Normalizers t := by
  let seed := relabel names.symm s
  obtain ⟨a, joinedValues, observed⟩ :=
    values (witnessRest (literalRest (cfg rest))) seed
      (source_memory (names := names) (source := "candidate_vbmm_7") (by decide +kernel) first)
      (source_memory (names := names) (source := "candidate_vbmm_9") (by decide +kernel) second)
  obtain ⟨t, joinedNorms, normal⟩ := normalizers (projectionRest (witnessRest (literalRest (cfg rest)))) a
    (keep joinedValues (by decide +kernel) (source_memory (names := names)
      (source := "candidate_vlogsumexp_2") (by decide +kernel) firstLSE))
    (keep joinedValues (by decide +kernel) (source_memory (names := names)
      (source := "candidate_vlogsumexp_3") (by decide +kernel) secondLSE))
  have ran : Trace (backend rest) dsinkBounds (slice dsinkBody 446 10) seed t :=
    pin (joinedValues.concat joinedNorms) layout
  have safe := VeriTile.Triton.FP.AbsorbCandidateBounds.trace (backend rest) dsinkBounds
    (sourceBounds names limits) _ (bounded (backend rest)) _ ran.safe
  exact ⟨relabel names t, source.transfer_trace (backend rest) limits s t ran.ran safe,
    target_memory (names := names) (target := "candidate_vcat_5") (by decide +kernel)
      (keep joinedNorms (by decide +kernel) observed),
    target_memory (names := names) (target := "candidate_vcat_6") (by decide +kernel) normal⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateJoin

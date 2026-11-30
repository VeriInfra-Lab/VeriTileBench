import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceFrontSource.OutputWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceFrontSource.KeyWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.KeyWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionInputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ProjectionCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest inverse16 keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 5800000

private abbrev originalNames := ReferenceFrontSource.names
private abbrev candidateNames := CandidateFrontSource.names
private abbrev originalEngine (rest : Algebra Word) := witnessRest (literalRest (withBf16Sums rest))
private abbrev candidateEngine (rest : Algebra Word) := witnessRest (literalRest rest)

abbrev ScaledKey (s : State Word) (r : RegionName) :=
  MemoryAs s r 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16))

abbrev NarrowedKey (s : State Word) (r : RegionName) :=
  MemoryAs s r 917504 (fun i => bf (if i / 256 % 448 = 0 ∧ i % 256 = 0 then keyWord else plus16))

open ReferenceFrontSource (slice former limits)

attribute [local irreducible] relabel Kernels.original in
theorem original_output (rest : Algebra Word) (s : State Word)
    (weights : MemoryAs s "vmul_6" 1048576 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits (slice ReferenceFrontSource.targetBody 70 5) s t ∧
      MemoryAs t "vto_copy_6" 1048576 (fun _ => bf plus16) := by
  let seed := relabel originalNames.symm s
  let t := runOriginal15 (originalEngine rest) 1048576 seed
  have ran : Trace (model (withBf16Sums rest)) former (widthOriginal15 1048576).surfaceBody seed t.val :=
    ⟨t.property, safeOriginal15 (originalEngine rest) 1048576 seed former
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have prepared : Trace (backend rest) former (slice ReferenceFrontSource.donorBody 75 5) seed t.val :=
    Eq.mp (congrArg (fun m => Trace m former (slice ReferenceFrontSource.donorBody 75 5) seed t.val)
      (normalization_backend rest)) (pin ran rfl)
  have words := stageWordsOriginal15 (originalEngine rest) 1048576 seed (Nat.le_refl _)
    (source_memory (names := originalNames) (source := "vmul_6") (by decide +kernel) weights)
  exact ⟨relabel originalNames t.val, ReferenceFrontSource.OutputWeights.transport (backend rest) s t.val prepared,
    target_memory (names := originalNames) (source := "vto_copy_6") (by decide +kernel) words⟩

attribute [local irreducible] relabel Kernels.original in
theorem original_key (rest : Algebra Word) (s : State Word) (weight : ScaledKey s "vmul_5") :
    ∃ t, Trace (backend rest) limits (slice ReferenceFrontSource.targetBody 94 5) s t ∧
      NarrowedKey t "vto_copy_18" := by
  let seed := relabel originalNames.symm s
  let t := runOriginal14 (originalEngine rest) 917504 seed
  have ran : Trace (model (withBf16Sums rest)) former (widthOriginal14 917504).surfaceBody seed t.val :=
    ⟨t.property, safeOriginal14 (originalEngine rest) 917504 seed former
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have prepared : Trace (backend rest) former (slice ReferenceFrontSource.donorBody 70 5) seed t.val :=
    Eq.mp (congrArg (fun m => Trace m former (slice ReferenceFrontSource.donorBody 70 5) seed t.val)
      (normalization_backend rest)) (pin ran rfl)
  have words := stageWordsOriginal14 (originalEngine rest) 917504 seed (Nat.le_refl _)
    (source_memory (names := originalNames) (source := "vmul_5") (by decide +kernel) weight)
  exact ⟨relabel originalNames t.val, ReferenceFrontSource.KeyWeights.transport (backend rest) s t.val prepared,
    target_memory (names := originalNames) (source := "vto_copy_5") (by decide +kernel) words⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem candidate_key (rest : Algebra Word) (s : State Word) (weight : ScaledKey s "candidate_vmul_5") :
    ∃ t, Trace (model rest) limits (slice CandidateFrontSource.targetBody 85 5) s t ∧
      NarrowedKey t "candidate_vto_copy_18" := by
  let seed := relabel candidateNames.symm s
  let t := runCandidate14 (candidateEngine rest) 917504 seed
  have ran : Trace (model rest) CandidateFrontSource.former (widthCandidate14 917504).surfaceBody seed t.val :=
    ⟨t.property, safeCandidate14 (candidateEngine rest) 917504 seed CandidateFrontSource.former
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have words := stageWordsCandidate14 (candidateEngine rest) 917504 seed (Nat.le_refl _)
    (source_memory (names := candidateNames) (source := "candidate_vmul_5") (by decide +kernel) weight)
  exact ⟨relabel candidateNames t.val, CandidateFrontSource.KeyWeights.transport (model rest) s t.val (pin ran rfl),
    target_memory (names := candidateNames) (source := "candidate_vto_copy_5") (by decide +kernel) words⟩

#axiomsClean original_output
#axiomsClean original_key
#axiomsClean candidate_key
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ProjectionCasts

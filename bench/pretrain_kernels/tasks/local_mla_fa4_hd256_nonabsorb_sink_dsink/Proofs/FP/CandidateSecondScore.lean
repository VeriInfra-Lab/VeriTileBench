import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSecondScoreDots
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSecondScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SecondMaskScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateSecondScore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf headLane headLane32 scoreWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
  (widthCandidate66 runScoreCandidate66At widthCandidate67 widthCandidate68 widthCandidate69 widthCandidate70 widthCandidate71)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000
attribute [local irreducible] Transfers

open CandidateSecondScoreSource (dotNames maskNames dots_source mask_source mask_transfer)
private abbrev target := Kernels.candidate.surfaceBody
private abbrev bounds := WitnessInput.bounds
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds

private theorem layout :
    (target.drop 341).take 14 ++ (target.drop 355).take 22 = (target.drop 341).take 36 := rfl

private abbrev Query (s : State Word) :=
  MemoryAs s "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))

private abbrev Keys (s : State Word) :=
  MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (query : Query s) (keys : Keys s) :
    ∃ t, Trace (model rest) bounds ((target.drop 341).take 36) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)) := by
  obtain ⟨a, first, words⟩ := CandidateSecondScoreDots.execute rest s query keys
  let seed := relabel maskNames.symm a
  have inputs : MemoryAs seed "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) :=
    source_memory (names := maskNames) (source := "candidate_vbmm_4") (by decide +kernel) words
  obtain ⟨t, ran, scores, _⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.SecondMask.execute rest seed inputs
  have safe := trace (model rest) former (sourceBounds maskNames bounds) _ (mask_transfer _) seed ran.safe
  have second : Trace (model rest) bounds ((target.drop 355).take 22) a (relabel maskNames t) :=
    mask_source.transfer_trace (model rest) bounds a t ran.ran safe
  exact ⟨relabel maskNames t, pin (first.concat second) layout,
    target_memory (names := maskNames) (target := "candidate_vmasked_fill_3") (by decide +kernel) scores⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateSecondScore

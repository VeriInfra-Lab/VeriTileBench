import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SecondDotInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSecondScoreDots
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSecondScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SecondMaskScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.SecondScoreInputs

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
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
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)) ∧
      MemoryAs t "candidate_vto_copy_27" 262144
        (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_28" 262144
        (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) := by
  obtain ⟨a, first, words, knownQuery, knownKey⟩ := Dots.execute rest s query keys
  let seed := relabel maskNames.symm a
  have inputs : MemoryAs seed "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) :=
    source_memory (names := maskNames) (source := "candidate_vbmm_4") (by decide +kernel) words
  obtain ⟨t, ran, scores, _⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.SecondMask.execute rest seed inputs
  have safe := trace (model rest) former (sourceBounds maskNames bounds) _ (mask_transfer _) seed ran.safe
  have second : Trace (model rest) bounds ((target.drop 355).take 22) a (relabel maskNames t) :=
    mask_source.transfer_trace (model rest) bounds a t ran.ran safe
  have queryAfter : MemoryAs (relabel maskNames t) "candidate_vto_copy_27" 262144
      (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) := fun i hi =>
    (preserved (model rest) "candidate_vto_copy_27" i _ (by decide +kernel)
      a (relabel maskNames t) second.ran).trans (knownQuery i hi)
  exact ⟨relabel maskNames t, pin (first.concat second) layout,
    target_memory (names := maskNames) (target := "candidate_vmasked_fill_3") (by decide +kernel) scores, queryAfter,
    fun i hi => (preserved (model rest) "candidate_vto_copy_28" i _ (by decide +kernel) _ _ second.ran).trans (knownKey i hi)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.SecondScoreInputs

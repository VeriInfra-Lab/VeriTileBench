import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateHeadsDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateScoreTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateProjections
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource (names limits slice targetBody)
open CandidateScoreTransport (dsinkBody dsinkBounds)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 6500000

private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth (withLog rest))

abbrev Query (s : State Word) :=
  MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))

abbrev Key (s : State Word) :=
  MemoryAs s "candidate_vcat_4" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))

private theorem first_layout : slice dsinkBody 282 20 ++ slice dsinkBody 302 26 = slice dsinkBody 282 46 := rfl

private theorem first_frame {M : Algebra Word} {s t : State Word} {r : RegionName} {f : Nat → Cell Word}
    (ran : Trace M dsinkBounds (slice dsinkBody 302 26) s t)
    (frame : (slice dsinkBody 302 26).all (avoids r) = Bool.true)
    (word : MemoryAs s r 524288 f) : MemoryAs t r 524288 f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word) (input : CandidateRotary.Ready s)
    (keys : CandidateProjections.Key s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 272 46) s t ∧ Query t ∧ Key t ∧
      MemoryAs t "candidate_vmasked_fill_4" 131072 (fun i => fp (newCausalHDWord i)) := by
  let seed := relabel names.symm s
  obtain ⟨a, heads, q, k, wideQ, wideK⟩ := CandidateHeadsDonor.execute (cfg rest) seed
    (source_memory (names := names) (source := "candidate_vmm_1") (by decide +kernel) input.query)
    (source_memory (names := names) (source := "candidate_vbmm_4") (by decide +kernel) keys)
    (source_memory (names := names) (source := "candidate_vcat") (by decide +kernel) input.queryRotary)
    (source_memory (names := names) (source := "candidate_vcat_1") (by decide +kernel) input.keyRotary)
  obtain ⟨t, scores, words⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidateScores.first (cfg rest) a wideQ wideK
  have ran : Trace (backend rest) dsinkBounds (slice dsinkBody 282 46) seed t :=
    pin (heads.concat scores) first_layout
  exact ⟨relabel names t, CandidateScoreTransport.first (backend rest) s t ran,
    target_memory (names := names) (source := "candidate_vcat_5") (target := "candidate_vcat_3")
      (by decide +kernel) (first_frame (r := "candidate_vcat_5") scores (by decide +kernel) q),
    target_memory (names := names) (source := "candidate_vcat_6") (target := "candidate_vcat_4")
      (by decide +kernel) (first_frame (r := "candidate_vcat_6") scores (by decide +kernel) k),
    target_memory (names := names) (target := "candidate_vmasked_fill_4") (by decide +kernel) words⟩

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word) (query : Query s) (key : Key s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 349 36) s t ∧
      MemoryAs t "candidate_vmasked_fill_5" 131072 (fun i => fp (newCausalHDWord i)) := by
  obtain ⟨t, ran, words⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidateScores.second
    (cfg rest) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vcat_5") (by decide +kernel) query)
    (source_memory (names := names) (source := "candidate_vcat_6") (by decide +kernel) key)
  exact ⟨relabel names t, CandidateScoreTransport.second (backend rest) s t ran,
    target_memory (names := names) (target := "candidate_vmasked_fill_5") (by decide +kernel) words⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateScores

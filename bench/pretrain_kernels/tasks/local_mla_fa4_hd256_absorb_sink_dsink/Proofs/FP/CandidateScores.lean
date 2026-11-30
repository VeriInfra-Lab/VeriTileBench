import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScoreHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate55ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.FirstMaskScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSecondScore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores (runScoreCandidate55)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane headLane32 witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000

private abbrev before := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev body := Kernels.candidate.surfaceBody
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds

private theorem first_layout :
    (before.drop 294).take 4 ++ (before.drop 298).take 22 = (before.drop 294).take 26 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word)
    (query : CandidateScoreHeads.QueryFP32 s) (key : CandidateScoreHeads.KeyFP32 s) :
    ∃ t, Trace (model rest) limits ((body.drop 302).take 26) s t ∧
      MemoryAs t "candidate_vmasked_fill_4" 131072 (fun i => fp (newCausalHDWord i)) := by
  let names := CandidateScoreSource.First.names
  let seed := relabel names.symm s
  have q : MemoryAs seed "candidate_vto_copy_22" 262144
      (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) :=
    source_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel) query
  have k : MemoryAs seed "candidate_vto_copy_23" 262144
      (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) :=
    source_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) key
  obtain ⟨a, dot, _, score⟩ :=
    runScoreCandidate55 (witnessRest (literalRest rest)) former seed q k
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, masked, word, _⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.FirstMask.execute rest a score
  have ran : Trace (model rest) former ((before.drop 294).take 26) seed t :=
    pin (dot.concat masked) first_layout
  exact ⟨relabel names t, CandidateScoreSource.First.transport (model rest) s t ran,
    target_memory (names := names) (target := "candidate_vmasked_fill_4") (by decide +kernel) word⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word)
    (query : CandidateScoreHeads.Query s) (key : CandidateScoreHeads.Key s) :
    ∃ t, Trace (model rest) limits ((body.drop 369).take 36) s t ∧
      MemoryAs t "candidate_vmasked_fill_5" 131072 (fun i => fp (newCausalHDWord i)) := by
  let names := CandidateScoreSource.Second.names
  let seed := relabel names.symm s
  have q : MemoryAs seed "candidate_vcat_2" 524288
      (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) :=
    source_memory (names := names) (source := "candidate_vcat_2") (by decide +kernel) query
  have k : MemoryAs seed "candidate_vcat_3" 524288
      (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) :=
    source_memory (names := names) (source := "candidate_vcat_3") (by decide +kernel) key
  obtain ⟨t, ran, word⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateSecondScore.execute rest seed q k
  exact ⟨relabel names t, CandidateScoreSource.Second.transport (model rest) s t ran,
    target_memory (names := names) (target := "candidate_vmasked_fill_5") (by decide +kernel) word⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateScores

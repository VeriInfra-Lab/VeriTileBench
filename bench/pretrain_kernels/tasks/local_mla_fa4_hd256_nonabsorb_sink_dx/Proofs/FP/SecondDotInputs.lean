import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSecondScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate66ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.SecondScoreInputs.Dots

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf headLane headLane32 scoreWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkSecondHeadWidening
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
  (widthCandidate66 runScoreCandidate66At widthCandidate67 widthCandidate68 widthCandidate69 widthCandidate70 widthCandidate71)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 1000000
set_option pp.maxSteps 2400
attribute [local irreducible] Transfers

open CandidateSecondScoreSource (dotNames maskNames dots_source mask_source mask_transfer)
private abbrev target := Kernels.candidate.surfaceBody
private abbrev bounds := WitnessInput.bounds
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds

private abbrev Query (s : State Word) :=
  MemoryAs s "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))

private abbrev Keys (s : State Word) :=
  MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))

private abbrev queryCode := (widthCandidate64 262144).surfaceBody
private abbrev keyCode := (widthCandidate65 262144).surfaceBody
private abbrev scoreCode := (widthCandidate66 32768 16384 128 128).surfaceBody

private abbrev WideQuery (s : State Word) :=
  MemoryAs s "candidate_vto_copy_26" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))

private abbrev WideKeys (s : State Word) :=
  MemoryAs s "candidate_vto_copy_27" 262144
    (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))

attribute [local irreducible] runCandidate64 in
private theorem widen_query (rest : Algebra Word) (caps : RegionName → Nat) (s : State Word)
    (readable : 524288 ≤ caps "candidate_vcat_2") (writable : 262144 ≤ caps "candidate_vto_copy_26")
    (query : Query s) (keys : Keys s) :
    ∃ t, Trace (model rest) caps queryCode s t ∧ WideQuery t ∧ Keys t := by
  let cfg := witnessRest (literalRest rest)
  let a := runCandidate64 cfg 262144 s
  have ran : Trace (model rest) caps queryCode s a.val :=
    ⟨a.property, safeCandidate64 cfg 262144 s caps readable (Nat.le_refl _) writable⟩
  have queryWords : WideQuery a.val := stageWordsCandidate64 cfg 262144 s query
  have keyWords : Keys a.val := fun i live =>
    (frameCandidate64 cfg 262144 s "candidate_vcat_3" i (Or.inl (by decide))).trans (keys i live)
  exact ⟨a.val, ran, queryWords, keyWords⟩

attribute [local irreducible] runCandidate65 in
private theorem widen_keys (rest : Algebra Word) (caps : RegionName → Nat) (s : State Word)
    (readable : 524288 ≤ caps "candidate_vcat_3") (writable : 262144 ≤ caps "candidate_vto_copy_27")
    (keys : Keys s) (query : WideQuery s) :
    ∃ t, Trace (model rest) caps keyCode s t ∧ WideQuery t ∧ WideKeys t := by
  let cfg := witnessRest (literalRest rest)
  let a := runCandidate65 cfg 262144 s
  have ran : Trace (model rest) caps keyCode s a.val :=
    ⟨a.property, safeCandidate65 cfg 262144 s caps readable (Nat.le_refl _) writable⟩
  have keyWords : WideKeys a.val := stageWordsCandidate65 cfg 262144 s keys
  have queryWords : WideQuery a.val := fun i live =>
    (frameCandidate65 cfg 262144 s "candidate_vto_copy_26" i (Or.inl (by decide))).trans (query i live)
  exact ⟨a.val, ran, queryWords, keyWords⟩

private abbrev caps := sourceBounds dotNames bounds

private theorem query_input_bound : 524288 ≤ caps "candidate_vcat_2" := by decide +kernel
private theorem query_scratch_bound : 262144 ≤ caps "candidate_vto_copy_26" := by decide +kernel
private theorem key_input_bound : 524288 ≤ caps "candidate_vcat_3" := by decide +kernel
private theorem key_scratch_bound : 262144 ≤ caps "candidate_vto_copy_27" := by decide +kernel
private theorem output_bound : 131072 ≤ caps "candidate_vbmm_4" := by decide +kernel

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (query : Query s) (keys : Keys s) :
    ∃ t, Trace (model rest) bounds ((target.drop 341).take 14) s t ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) ∧
      MemoryAs t "candidate_vto_copy_27" 262144
        (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_28" 262144
        (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) := by
  let seed := relabel dotNames.symm s
  let cfg := witnessRest (literalRest rest)
  have querySeed : Query seed :=
    source_memory (names := dotNames) (source := "candidate_vcat_2") (by decide +kernel) query
  have keySeed : Keys seed :=
    source_memory (names := dotNames) (source := "candidate_vcat_3") (by decide +kernel) keys
  obtain ⟨a, ranA, queryWords, intactKeys⟩ :=
    widen_query rest caps seed query_input_bound query_scratch_bound querySeed keySeed
  obtain ⟨b, ranB, wideQuery, wideKeys⟩ :=
    widen_keys rest caps a key_input_bound key_scratch_bound intactKeys queryWords
  obtain ⟨t, ranDot, frame, words⟩ := runScoreCandidate66At cfg caps 32768 16384 b wideQuery wideKeys
    query_scratch_bound key_scratch_bound output_bound rfl rfl
  have both : Trace (model rest) caps (queryCode ++ keyCode ++ scoreCode) seed t :=
    (ranA.concat ranB).concat ranDot
  have savedQuery : WideQuery t := fun i hi =>
    (frame "candidate_vto_copy_26" i (Or.inl (by decide))).trans (wideQuery i hi)
  have savedKeys : WideKeys t := fun i hi =>
    (frame "candidate_vto_copy_27" i (Or.inl (by decide))).trans (wideKeys i hi)
  exact ⟨relabel dotNames t, dots_source.transfer_trace (model rest) bounds s t both.ran both.safe,
    target_memory (names := dotNames) (target := "candidate_vbmm_4") (by decide +kernel) words,
    target_memory (names := dotNames) (source := "candidate_vto_copy_26")
      (target := "candidate_vto_copy_27") (by decide +kernel) savedQuery,
    target_memory (names := dotNames) (source := "candidate_vto_copy_27") (target := "candidate_vto_copy_28") (by decide +kernel) savedKeys⟩

#axiomsClean widen_query
#axiomsClean widen_keys
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.SecondScoreInputs.Dots

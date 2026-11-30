import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateExecutionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateHeadConcatenation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateQueryHeadExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateKeyHeadExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateScoreHeads

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane headLane32 witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.CandidateHeadConcatenation
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution (one_write)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyNormalization (retain_words)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev code := (body.drop 282).take 20

abbrev Query (s : State Word) :=
  MemoryAs s "candidate_vcat_5" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))

abbrev Key (s : State Word) :=
  MemoryAs s "candidate_vcat_6" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))

abbrev QueryFP32 (s : State Word) :=
  MemoryAs s "candidate_vto_copy_35" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))

abbrev KeyFP32 (s : State Word) :=
  MemoryAs s "candidate_vto_copy_36" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))

private abbrev before := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private theorem layout :
    ((before.drop 274).take 5 ++ (before.drop 279).take 5) ++
      ((widthCandidate53 262144).surfaceBody ++ (widthCandidate54 262144).surfaceBody) =
    (before.drop 274).take 20 := rfl

private theorem pack (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (key : MemoryAs s "candidate_vbmm" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))))
    (queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) former ((before.drop 274).take 5 ++
      (before.drop 279).take 5) s t ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) := by

  obtain ⟨a, qRun, packedQ, qFrame⟩ := HeadConcatenationExecution.CandidateQuery.execute rest s query queryRotary
  obtain ⟨t, kRun, packedK, kFrame⟩ := HeadConcatenationExecution.CandidateKey.execute rest a
    (retain_words qFrame (by decide) key) (retain_words qFrame (by decide) keyRotary)
  exact ⟨t, qRun.concat kRun, retain_words kFrame (by decide) packedQ, packedK⟩

attribute [local irreducible] runCandidate53 in
private theorem query_widening (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144)
    (input : MemoryAs s "candidate_vcat_2" 524288
      (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (model rest) former (widthCandidate53 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_22" rows (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      Frames [("candidate_vto_copy_22",rows)] s t := by
  let primitive := witnessRest (literalRest rest)
  let next := runCandidate53 primitive rows s
  have executed : Trace (model rest) former (widthCandidate53 rows).surfaceBody s next.val :=
    ⟨next.property, safeCandidate53 primitive rows s former
      (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have frame : Frames [("candidate_vto_copy_22",rows)] s next.val :=
    one_write (frameCandidate53 primitive rows s)
  have words : MemoryAs next.val "candidate_vto_copy_22" rows
      (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) :=
    stageWordsCandidate53 primitive rows s input
  exact ⟨next.val,executed,words,frame⟩

attribute [local irreducible] runCandidate54 in
private theorem key_widening (rest : Algebra Word) (s : State Word) (rows : Nat)
    (fit : rows ≤ 262144)
    (input : MemoryAs s "candidate_vcat_3" 524288
      (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (model rest) former (widthCandidate54 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_23" rows (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) ∧
      Frames [("candidate_vto_copy_23",rows)] s t := by
  let primitive := witnessRest (literalRest rest)
  let next := runCandidate54 primitive rows s
  have executed : Trace (model rest) former (widthCandidate54 rows).surfaceBody s next.val :=
    ⟨next.property, safeCandidate54 primitive rows s former
      (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  have frame : Frames [("candidate_vto_copy_23",rows)] s next.val :=
    one_write (frameCandidate54 primitive rows s)
  have words : MemoryAs next.val "candidate_vto_copy_23" rows
      (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) :=
    stageWordsCandidate54 primitive rows s input
  exact ⟨next.val,executed,words,frame⟩


private theorem widen (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (key : MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (model rest) former ((widthCandidate53 262144).surfaceBody ++
      (widthCandidate54 262144).surfaceBody) s t ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_22" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_23" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))) := by

  obtain ⟨a, qRun, qWords, qFrame⟩ := query_widening rest s 262144 (Nat.le_refl _) query
  obtain ⟨t, kRun, kWords, kFrame⟩ := key_widening rest a 262144 (Nat.le_refl _)
    (retain_words qFrame (by decide) key)
  have frame := qFrame.append kFrame
  exact ⟨t, qRun.concat kRun, retain_words frame (by decide) query, retain_words frame (by decide) key,
    retain_words kFrame (by decide) qWords, kWords⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (prepared : CandidateExecutionPrefix.Ready s) :
    ∃ t, Trace (model rest) limits code s t ∧ Query t ∧ Key t ∧ QueryFP32 t ∧ KeyFP32 t := by
  let names := CandidateScoreSource.Heads.names
  let seed := relabel names.symm s
  have sourceQ : MemoryAs seed "candidate_vmm_1" 524288
      (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) :=
    source_memory (names := names) (source := "candidate_vmm_1") (by decide +kernel) prepared.query
  have keys : MemoryAs s "candidate_vbmm_4" 393216
      (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) := by
    intro i live
    have lane : i % 1536 % 192 = i % 192 := by omega
    simpa only [CandidateKeyProjection.outputWord, lane] using prepared.key i live
  have sourceK : MemoryAs seed "candidate_vbmm" 393216
      (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) :=
    source_memory (names := names) (source := "candidate_vbmm") (by decide +kernel) keys
  have rotaryQ : MemoryAs seed "candidate_vcat" 131072 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vcat") (by decide +kernel) prepared.queryRotary
  have rotaryK : MemoryAs seed "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vcat_1") (by decide +kernel) prepared.keyRotary
  obtain ⟨a, packed, query, key⟩ := pack rest seed sourceQ sourceK rotaryQ rotaryK
  obtain ⟨t, widened, q, k, wq, wk⟩ := widen rest a query key
  exact ⟨relabel names t, CandidateScoreSource.Heads.transport (model rest) s t (pin (packed.concat widened) layout),
    target_memory (names := names) (target := "candidate_vcat_5") (by decide +kernel) q,
    target_memory (names := names) (target := "candidate_vcat_6") (by decide +kernel) k,
    target_memory (names := names) (target := "candidate_vto_copy_35") (by decide +kernel) wq,
    target_memory (names := names) (target := "candidate_vto_copy_36") (by decide +kernel) wk⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateScoreHeads

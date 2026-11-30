import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateHeadPacking
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateExecutionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateFirstHeadSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateFirstScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateSecondHeadSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateSecondScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.PlainFirstScore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open RenamedMemory (source_memory target_memory)
open WitnessFrames (covered)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17500000

private abbrev limits :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev surface := SourceLayout.candidate
private abbrev plain := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev donorLimits := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive (withBf16Sums rest)

private abbrev numerical (rest : Algebra Word) :=
  withKeyWidth (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest))

abbrev Query (s : State Word) :=
  MemoryAs s "candidate_vcat_5" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))

abbrev Key (s : State Word) :=
  MemoryAs s "candidate_vcat_6" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))

private theorem widening_source :
    (widthCandidate53 196608).surfaceBody ++ (widthCandidate54 196608).surfaceBody =
      (plain.drop 274).take 10 := rfl

private abbrev SourceQuery (s : State Word) :=
  MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))

private abbrev SourceKey (s : State Word) :=
  MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))

private abbrev WideQuery (s : State Word) (rows : Nat) :=
  MemoryAs s "candidate_vto_copy_20" rows (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))

private abbrev WideKey (s : State Word) (rows : Nat) :=
  MemoryAs s "candidate_vto_copy_21" rows (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))

attribute [local irreducible] runCandidate53 in
private theorem widen_query (M : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 196608) (query : SourceQuery s) (key : SourceKey s) :
    ∃ t, Trace (model M) bounds (widthCandidate53 rows).surfaceBody s t ∧ WideQuery t rows ∧ SourceKey t := by
  let t := runCandidate53 M rows s
  have ran : Trace (model M) bounds (widthCandidate53 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate53 M rows s bounds (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  exact ⟨t.val, ran, stageWordsCandidate53 M rows s fit query,
    fun i live => (frameCandidate53 M rows s "candidate_vcat_3" i (Or.inl (by decide))).trans (key i live)⟩

attribute [local irreducible] runCandidate54 in
private theorem widen_key (M : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 196608) (query : WideQuery s rows) (key : SourceKey s) :
    ∃ t, Trace (model M) bounds (widthCandidate54 rows).surfaceBody s t ∧ WideQuery t rows ∧ WideKey t rows := by
  let t := runCandidate54 M rows s
  have ran : Trace (model M) bounds (widthCandidate54 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate54 M rows s bounds (by decide +kernel) fit (fit.trans (by decide +kernel))⟩
  exact ⟨t.val, ran,
    fun i live => (frameCandidate54 M rows s "candidate_vto_copy_20" i (Or.inl (by decide))).trans (query i live),
    stageWordsCandidate54 M rows s fit key⟩

#axiomsClean widen_query
#axiomsClean widen_key

attribute [local irreducible] relabel in
private theorem widen (M : Algebra Word) (s : State Word) (query : Query s) (key : Key s) :
    ∃ t, Trace (model M) limits ((surface.drop 292).take 10) s t ∧
      MemoryAs t "candidate_vto_copy_35" 196608 (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0)))) ∧
      MemoryAs t "candidate_vto_copy_36" 196608 (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0)))) := by
  let names := CandidateFirstHeadSource.names
  let input := relabel names.symm s
  obtain ⟨a, first, q, k⟩ := widen_query M 196608 input (Nat.le_refl _)
    (source_memory (names := names) (by decide +kernel) query)
    (source_memory (names := names) (by decide +kernel) key)
  obtain ⟨t, second, qFinal, kFinal⟩ := widen_key M 196608 a (Nat.le_refl _) q k
  exact ⟨relabel names t,
    CandidateFirstHeadSource.transport (model M) s t (pin (first.concat second) widening_source),
    target_memory (names := names) (by decide +kernel) qFinal,
    target_memory (names := names) (by decide +kernel) kFinal⟩

private theorem first_capacity :
    ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ sourceBounds ScoreSource.firstScoreNames donorLimits r :=
  covered (by decide +kernel)

private theorem first_partition :
    (surface.drop 282).take 10 ++ ((surface.drop 292).take 10 ++ (surface.drop 302).take 26) =
      (surface.drop 282).take 46 := rfl

private theorem query_retained :
    ((surface.drop 292).take 10 ++ (surface.drop 302).take 26).all
      (avoids "candidate_vcat_5") = Bool.true := by decide +kernel

private theorem key_retained :
    ((surface.drop 292).take 10 ++ (surface.drop 302).take 26).all
      (avoids "candidate_vcat_6") = Bool.true := by decide +kernel

attribute [local irreducible] relabel
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (queryHeads : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (keys : MemoryAs s "candidate_vbmm_4" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.backend rest) limits ((surface.drop 282).take 46) s t ∧
      MemoryAs t "candidate_vmasked_fill_4" 131072 (fun i => fp (newCausalWord i)) ∧ Query t ∧ Key t := by
  obtain ⟨a, heads, query, key⟩ := CandidateHeadPacking.execute (primitive rest) s
    queryHeads keys queryRotary keyRotary
  obtain ⟨b, wide, wideQuery, wideKey⟩ := widen (primitive rest) a query key
  let names := CandidateFirstScoreSource.names
  obtain ⟨t, runScore, score, _⟩ := ScoreExecution.firstScore (numerical rest) donorLimits
    (relabel names.symm b) first_capacity
    (source_memory (names := names) (by decide +kernel) wideQuery)
    (source_memory (names := names) (by decide +kernel) wideKey)
  have bound := CandidateFirstScoreSource.transport (SinkPreparation.backend rest) b t runScore
  have stays := wide.concat bound
  exact ⟨relabel names t, pin (heads.concat (wide.concat bound)) first_partition,
    target_memory (names := names) (by decide +kernel) score,
    fun i live => (preserved (SinkPreparation.backend rest) "candidate_vcat_5" i _ query_retained _ _ stays.ran).trans (query i live),
    fun i live => (preserved (SinkPreparation.backend rest) "candidate_vcat_6" i _ key_retained _ _ stays.ran).trans (key i live)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.PlainFirstScore

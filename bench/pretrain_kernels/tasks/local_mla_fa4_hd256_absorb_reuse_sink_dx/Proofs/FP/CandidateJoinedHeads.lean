import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseProjectionSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseProjectionSource.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseJoinSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseJoinSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScoreHeads

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateJoinedHeads

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_dsink
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReuseProjectionSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

private abbrev projection := ReuseProjectionSource.names
private abbrev packing := ReuseJoinSource.names
private abbrev setup (rest : Algebra Word) := withBf16Sums (withKeyWidth (withLog rest))

structure Input (s : State Word) : Prop where
  latent : MemoryAs s "candidate_vto_copy_21" 131072 (fun _ => bf keyLatent)
  weights : MemoryAs s "candidate_vto_copy_5" 1835008
    (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  query : CandidateCasts.HeadWords s "candidate_vmm_1" Bool.true
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (known i hi)

private theorem projection_layout : slice targetBody 500 4 ++ slice targetBody 504 4 =
    slice targetBody 500 8 := rfl

private theorem join_layout : slice targetBody 508 5 ++ slice targetBody 513 5 =
    slice targetBody 508 10 := rfl

private theorem layout : slice targetBody 500 8 ++ slice targetBody 508 10 =
    slice targetBody 500 18 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 500 18) s t ∧
      CandidateCasts.HeadWords t "candidate_vcat_6" Bool.true ∧
      CandidateCasts.HeadWords t "candidate_vcat_7" Bool.false ∧
      CandidateCasts.Zeros t "candidate_vbmm_5" := by
  let M := backend rest
  obtain ⟨a, keyRun, keys⟩ := CandidateKeyProjection.execute (primitive (setup rest)) (relabel projection.symm s)
    (source_memory (names := projection) (source := "candidate_vto_copy_22") (target := "candidate_vto_copy_21") (by decide +kernel) input.latent)
    (source_memory (names := projection) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel) input.weights)
  let b := relabel projection a
  have key := ReuseProjectionSource.Key.transport M s a keyRun
  obtain ⟨c, valueRun, values⟩ := CandidateValueProjection.execute (primitive (setup rest)) (relabel projection.symm b)
    (source_memory (names := projection) (source := "candidate_vto_copy_22") (target := "candidate_vto_copy_21") (by decide +kernel)
      (keep key (by decide +kernel) input.latent))
    (source_memory (names := projection) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel)
      (keep key (by decide +kernel) input.weights))
  let d := relabel projection c
  have value := ReuseProjectionSource.Value.transport M b c valueRun
  have projected := pin (key.concat value) projection_layout
  have keyWords : MemoryAs d "candidate_vbmm_4" 393216
      (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) := by
    have read := keep value (by decide +kernel)
      (target_memory (names := projection) (source := "candidate_vbmm_4")
        (target := "candidate_vbmm_4") (by decide +kernel) keys)
    intro i hi
    have lane : i % 1536 % 192 = i % 192 := by omega
    simpa only [CandidateKeyProjection.outputWord, lane] using read i hi
  obtain ⟨e, qRun, query, _⟩ := HeadConcatenationExecution.CandidateQuery.execute
    (setup rest) (relabel packing.symm d)
    (source_memory (names := packing) (source := "candidate_vmm_1") (target := "candidate_vmm_1") (by decide +kernel)
      (keep projected (by decide +kernel) input.query))
    (source_memory (names := packing) (source := "candidate_vcat") (target := "candidate_vcat") (by decide +kernel)
      (keep projected (by decide +kernel) input.queryRotary))
  let f := relabel packing e
  have qPacked := ReuseJoinSource.Query.transport M d e qRun
  obtain ⟨g, kRun, joinedKey, _⟩ := HeadConcatenationExecution.CandidateKey.execute
    (setup rest) (relabel packing.symm f)
    (source_memory (names := packing) (source := "candidate_vbmm") (target := "candidate_vbmm_4") (by decide +kernel)
      (keep qPacked (by decide +kernel) keyWords))
    (source_memory (names := packing) (source := "candidate_vcat_1") (target := "candidate_vcat_1") (by decide +kernel)
      (keep qPacked (by decide +kernel) (keep projected (by decide +kernel) input.keyRotary)))
  have kPacked := ReuseJoinSource.Key.transport M f g kRun
  have joined := pin (qPacked.concat kPacked) join_layout
  exact ⟨relabel packing g, pin (projected.concat joined) layout,
    keep kPacked (by decide +kernel)
      (target_memory (names := packing) (source := "candidate_vcat_2") (target := "candidate_vcat_6") (by decide +kernel) query),
    target_memory (names := packing) (source := "candidate_vcat_3") (target := "candidate_vcat_7") (by decide +kernel) joinedKey,
    keep joined (by decide +kernel)
      (target_memory (names := projection) (source := "candidate_vbmm_5") (target := "candidate_vbmm_5") (by decide +kernel) values)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateJoinedHeads

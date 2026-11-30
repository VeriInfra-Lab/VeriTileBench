import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseKeyValueExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.ReferenceSparseForwardSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseTraceSlice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceAttentionExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open SparseQueryComputation (backend)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 18000000
attribute [local irreducible] relabel

private theorem keep {M : Algebra Word} {bounds : RegionName → Nat} {code : List ComputeStmt}
    {r : RegionName} {s t : State Word} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (prior : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (prior i hi)

structure Ready (s : State Word) : Prop where
  heads : SparseReferenceLogits.Heads "" s
  firstQuery : SparseReferenceLogits.WideQuery s "vto_copy_20"
  secondQuery : SparseReferenceLogits.WideQuery s "vto_copy_23"
  firstProb : MemoryAs s "vsoftmax" 131072 SparseStableSoftmax.probabilityWord
  secondProb : MemoryAs s "vsoftmax_1" 131072 SparseStableSoftmax.probabilityWord
  firstWeight : MemoryAs s "vto_copy_22" 131072 (fun i => bf (word i))
  secondWeight : MemoryAs s "vto_copy_25" 131072 (fun i => bf (word i))
  values : MemoryAs s "vbmm_1" 262144 (fun _ => bf plus16)
  gradient : MemoryAs s "vmm_4" 262144 (fun i => bf (SparseOverflowWords.projected i))
  latent : MemoryAs s "vto_copy_19" 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

private abbrev R := ReferenceSparseForwardSource.donor
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count

private theorem interval :
    slice R 264 46 ++ (slice R 310 16 ++ (slice R 326 36 ++ slice R 362 16)) =
    slice R 264 114 := rfl

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.original.surfaceBody.take 386) s t ∧ Ready t := by
  let M := witnessRest (withKeyWidth rest)
  let names := ReferenceSparseForwardSource.names
  let body := Kernels.original.surfaceBody
  obtain ⟨a, prefixRun, saved⟩ := SparseKeyValueExecution.original rest s input
  let seed := relabel names.symm a
  have initial : SparseKeyValue.Readback "" "vbmm" "vbmm_1" seed :=
    ⟨source_memory (names := names) (by decide +kernel) saved.query,
      source_memory (names := names) (by decide +kernel) saved.queryRotary,
      source_memory (names := names) (by decide +kernel) saved.keyRotary,
      source_memory (names := names) (by decide +kernel) saved.key,
      source_memory (names := names) (by decide +kernel) saved.value,
      source_memory (names := names) (by decide +kernel) saved.normalized,
      source_memory (names := names) (by decide +kernel) saved.outputWeight⟩
  obtain ⟨b, score1, heads, logits1, wide1⟩ := SparseReferenceLogits.first M seed initial
  obtain ⟨c, stable1, prob1, weight1⟩ := SparseStableSoftmax.execute (withKeyWidth rest) .first b logits1
  have heads' : SparseReferenceLogits.Heads "" c :=
    ⟨keep stable1 (by decide +kernel) heads.query, keep stable1 (by decide +kernel) heads.key⟩
  obtain ⟨d, score2, logits2, wide2⟩ := SparseReferenceLogits.second M c heads'
  obtain ⟨e, stable2, prob2, weight2⟩ := SparseStableSoftmax.execute (withKeyWidth rest) .second d logits2
  have both := score2.concat stable2
  have all := pin (score1.concat (stable1.concat both)) interval
  have moved : Trace (backend rest) BufferBounds.bounds (slice body 264 114) a (relabel names e) :=
    SparseTraceSlice.transfer _ ReferenceSparseForwardSource.binding (ReferenceSparseForwardSource.bounded _)
      184 114 a e all
  have forward := concatenate_prefix (body := body) (offset := 264) (count := 114) prefixRun moved
  obtain ⟨t, project, dy⟩ := SparseOverflowProjectionSource.original M _
    (keep forward (by decide +kernel) gradient) (keep moved (by decide +kernel) saved.outputWeight)
  have afterKv := moved.concat project
  refine ⟨t, concatenate_prefix (body := body) (offset := 378) (count := 8) forward project, ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, keep afterKv (by decide +kernel) saved.value, dy,
    keep afterKv (by decide +kernel) saved.normalized⟩
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel)
      (keep both (by decide +kernel) heads'.query))
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel)
      (keep both (by decide +kernel) heads'.key))
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel)
      (keep (stable1.concat both) (by decide +kernel) wide1))
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel)
      (keep stable2 (by decide +kernel) wide2))
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel)
      (keep both (by decide +kernel) prob1))
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel) prob2)
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel)
      (keep both (by decide +kernel) weight1))
  · exact keep project (by decide +kernel) (target_memory (names := names) (by decide +kernel) weight2)

#axiomsClean original
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceAttentionExecution

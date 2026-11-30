import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseStableSoftmax

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open SparseQueryPrefix (backend)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 23000000

private theorem retain {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i bound => (preserved M r i code frame s t ran.ran).trans (data i bound)

structure Ready (s : State Word) : Prop where
  heads : SparseReferenceLogits.Heads "" s
  firstQuery : SparseReferenceLogits.WideQuery s "vto_copy_21"
  secondQuery : SparseReferenceLogits.WideQuery s "vto_copy_24"
  firstProb : MemoryAs s "vsoftmax" 131072 SparseStableSoftmax.probabilityWord
  secondProb : MemoryAs s "vsoftmax_1" 131072 SparseStableSoftmax.probabilityWord
  firstWeight : MemoryAs s "vto_copy_23" 131072 (fun i => bf (word i))
  secondWeight : MemoryAs s "vto_copy_26" 131072 (fun i => bf (word i))
  values : MemoryAs s "vbmm_1" 262144 (fun _ => bf plus16)
  upstream : MemoryAs s "vmm_4" 262144 (fun i => bf (SparseGradientProjection.projectedGradient i))
  latent : MemoryAs s "vto_copy_20" 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

theorem execute (rest : Algebra Word) (s : State Word) (input : SparseCandidateParameters.Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseUpstream.upstream i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.original.surfaceBody.take 386) s t ∧ Ready t := by
  let prep := withKeyWidth rest
  let M := witnessRest prep
  let body := Kernels.original.surfaceBody
  obtain ⟨a, front, saved⟩ := SparseKeyValue.original rest s input
  obtain ⟨b, score1, heads, logits1, firstQuery⟩ := SparseReferenceLogits.first M a saved
  obtain ⟨c, stable1, prob1, weight1⟩ := SparseStableSoftmax.execute prep .first b logits1
  have heads' : SparseReferenceLogits.Heads "" c :=
    ⟨retain stable1 (by decide +kernel) heads.query,
      retain stable1 (by decide +kernel) heads.key⟩
  obtain ⟨d, score2, logits2, secondQuery⟩ := SparseReferenceLogits.second M c heads'
  obtain ⟨e, stable2, prob2, weight2⟩ := SparseStableSoftmax.execute prep .second d logits2
  have two := score2.concat stable2
  have attention := score1.concat (stable1.concat two)
  have through1 := concatenate_prefix (body := body) (offset := 264) (count := 46) front score1
  have through2 := concatenate_prefix (body := body) (offset := 310) (count := 16) through1 stable1
  have through3 := concatenate_prefix (body := body) (offset := 326) (count := 36) through2 score2
  have forward := concatenate_prefix (body := body) (offset := 362) (count := 16) through3 stable2
  obtain ⟨t, upstreamRun, upstream⟩ := SparseGradientProjection.original M e
    (retain forward (by decide +kernel) gradient)
    (retain attention (by decide +kernel) saved.outputWeight)
  have afterFirst := two.concat upstreamRun
  have afterKeyValue := attention.concat upstreamRun
  exact ⟨t, concatenate_prefix (body := body) (offset := 378) (count := 8) forward upstreamRun,
    ⟨⟨retain afterFirst (by decide +kernel) heads'.query,
       retain afterFirst (by decide +kernel) heads'.key⟩,
      retain (stable1.concat afterFirst) (by decide +kernel) firstQuery,
      retain (stable2.concat upstreamRun) (by decide +kernel) secondQuery,
      retain afterFirst (by decide +kernel) prob1,
      retain upstreamRun (by decide +kernel) prob2,
      retain afterFirst (by decide +kernel) weight1,
      retain upstreamRun (by decide +kernel) weight2,
      retain afterKeyValue (by decide +kernel) saved.value,
      upstream,
      retain afterKeyValue (by decide +kernel) saved.normalized⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceAttention

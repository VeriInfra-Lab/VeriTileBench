import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.QueryPass
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.KeyPass
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.ValuePass
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateAdjointNarrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateInputAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateScoreSource (body limits slice)
open CandidateScores (backend)
open CandidateProjections (keep)
open CandidateGradientCastPass (Output)
open CandidateAdjointNarrow (offset input output)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9500000

structure Ready (seq : Sequence) (s : State Word) : Prop where
  query : MemoryAs s (output seq .query) 196608 (fun _ => bf plus16)
  key : MemoryAs s (output seq .key) 196608 (fun _ => bf plus16)
  value : MemoryAs s (output seq .value) 131072 (fun _ => bf plus16)

private theorem source (seq : Sequence) :
    slice body (QueryPass.offset seq) 4 ++
     (slice body (offset seq .queryScale) 5 ++
      (slice body (offset seq .query) 5 ++
       (slice body (KeyPass.offset seq) 4 ++
        (slice body (offset seq .keyScale) 5 ++
         (slice body (offset seq .key) 5 ++
          (slice body (ValuePass.offset seq) 4 ++ slice body (offset seq .value) 5)))))) =
    slice body (QueryPass.offset seq) 37 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : Output seq s) (delta : CandidateDeltas.Delta seq s) (weights : CandidateDeltas.Rebuilt seq s) :
    ∃ t, Trace (backend rest) limits (slice body (QueryPass.offset seq) 37) s t ∧ Ready seq t := by
  obtain ⟨a, queryDot, query32⟩ := QueryPass.execute rest seq s delta casts.key
  have scaleQ : MemoryAs a (input seq .queryScale) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact query32
  obtain ⟨b, scaledQ, scaledQuery⟩ := CandidateAdjointNarrow.execute rest seq .queryScale a scaleQ
  have canNarrowQ : MemoryAs b (input seq .query) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact scaledQuery
  obtain ⟨c, narrowedQ, q⟩ := CandidateAdjointNarrow.execute rest seq .query b canNarrowQ
  have queryTrace := queryDot.concat (scaledQ.concat narrowedQ)
  obtain ⟨d, keyDot, key32⟩ := KeyPass.execute rest seq c
    (keep queryTrace (by cases seq <;> decide +kernel) delta)
    (keep queryTrace (by cases seq <;> decide +kernel) casts.query)
  have scaleK : MemoryAs d (input seq .keyScale) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact key32
  obtain ⟨e, scaledK, scaledKey⟩ := CandidateAdjointNarrow.execute rest seq .keyScale d scaleK
  have canNarrowK : MemoryAs e (input seq .key) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact scaledKey
  obtain ⟨f, narrowedK, k⟩ := CandidateAdjointNarrow.execute rest seq .key e canNarrowK
  have keyTrace := keyDot.concat (scaledK.concat narrowedK)
  have throughKey := queryTrace.concat keyTrace
  obtain ⟨g, valueDot, value32⟩ := ValuePass.execute rest seq f
    (keep throughKey (by cases seq <;> decide +kernel) weights)
    (keep throughKey (by cases seq <;> decide +kernel) casts.gradient)
  have canNarrowV : MemoryAs g (input seq .value) 131072 (fun _ => fp zero32) := by
    cases seq <;> exact value32
  obtain ⟨t, narrowedV, v⟩ := CandidateAdjointNarrow.execute rest seq .value g canNarrowV
  have tail := valueDot.concat narrowedV
  have ran := queryDot.concat (scaledQ.concat (narrowedQ.concat (keyDot.concat
    (scaledK.concat (narrowedK.concat tail)))))
  exact ⟨t, pin ran (source seq),
    ⟨keep (keyTrace.concat tail) (by cases seq <;> decide +kernel) q,
      keep tail (by cases seq <;> decide +kernel) k, v⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateInputAdjoint

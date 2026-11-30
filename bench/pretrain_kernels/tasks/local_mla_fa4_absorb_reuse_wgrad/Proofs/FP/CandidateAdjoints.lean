import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.FirstWeightSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.FirstWeightSource.Weight
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.SecondWeightSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.SecondWeightSource.Weight
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateAdjoints

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open FirstWeightSource (targetBody donorBody former limits slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 13000000

def sourceMap : Sequence → Renaming
  | .first => FirstWeightSource.names
  | .second => SecondWeightSource.names

def gradientPort (seq : Sequence) (side : CandidateAdjointNarrow.Stage) : RegionName :=
  (sourceMap seq).regions (CandidateAdjointNarrow.output seq side)

structure Ready (seq : Sequence) (s : State Word) : Prop where
  key : MemoryAs s (gradientPort seq .key) 196608 (fun _ => bf plus16)
  value : MemoryAs s (gradientPort seq .value) 131072 (fun _ => bf plus16)

private theorem load {s : State Word} (seq : Sequence) (w : CandidateCasts.Ready seq s) :
    CandidateGradientCastPass.Output seq (relabel (sourceMap seq).symm s) :=
  ⟨source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.query,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.key,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.value,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.upstream,
    source_memory (names := sourceMap seq) (by cases seq <;> decide +kernel) w.output⟩

private def weightStart : Sequence → Nat
  | .first => 526
  | .second => 649

private structure NumericReady (seq : Sequence) (s : State Word) : Prop where
  key : MemoryAs s (CandidateAdjointNarrow.output seq .key) 196608 (fun _ => bf plus16)
  value : MemoryAs s (CandidateAdjointNarrow.output seq .value) 131072 (fun _ => bf plus16)

private theorem adjoint_layout (seq : Sequence) :
    slice donorBody (CandidateInputAdjoint.KeyPass.offset seq) 4 ++
      (slice donorBody (CandidateAdjointNarrow.offset seq .keyScale) 5 ++
        (slice donorBody (CandidateAdjointNarrow.offset seq .key) 5 ++
          (slice donorBody (CandidateInputAdjoint.ValuePass.offset seq) 4 ++
            slice donorBody (CandidateAdjointNarrow.offset seq .value) 5))) =
      slice donorBody (weightStart seq) 23 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem weight_adjoints (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateGradientCastPass.Output seq s) (delta : CandidateDeltas.Delta seq s)
    (weights : CandidateDeltas.Rebuilt seq s) :
    ∃ t, Trace (backend rest) former (slice donorBody (weightStart seq) 23) s t ∧
      NumericReady seq t := by
  obtain ⟨a, keyDot, key32⟩ := CandidateInputAdjoint.KeyPass.execute rest seq s delta casts.query
  have scaleKey : MemoryAs a (CandidateAdjointNarrow.input seq .keyScale) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact key32
  obtain ⟨b, scaledKey, scaled⟩ := CandidateAdjointNarrow.execute rest seq .keyScale a scaleKey
  have narrowKey : MemoryAs b (CandidateAdjointNarrow.input seq .key) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact scaled
  obtain ⟨c, narrowedKey, key⟩ := CandidateAdjointNarrow.execute rest seq .key b narrowKey
  have throughKey := keyDot.concat (scaledKey.concat narrowedKey)
  obtain ⟨d, valueDot, value32⟩ := CandidateInputAdjoint.ValuePass.execute rest seq c
    (keep throughKey (by cases seq <;> decide +kernel) weights)
    (keep throughKey (by cases seq <;> decide +kernel) casts.gradient)
  have narrowValue : MemoryAs d (CandidateAdjointNarrow.input seq .value) 131072 (fun _ => fp zero32) := by
    cases seq <;> exact value32
  obtain ⟨t, narrowedValue, value⟩ := CandidateAdjointNarrow.execute rest seq .value d narrowValue
  have tail := valueDot.concat narrowedValue
  exact ⟨t, pin (keyDot.concat (scaledKey.concat (narrowedKey.concat tail))) (adjoint_layout seq),
    ⟨keep tail (by cases seq <;> decide +kernel) key, value⟩⟩

private theorem partition (seq : Sequence) :
    slice targetBody (CandidateCasts.offset seq + 25) 61 ++
      slice targetBody (CandidateCasts.offset seq + 86) 23 =
        slice targetBody (CandidateCasts.offset seq + 25) 84 := by cases seq <;> rfl

attribute [local irreducible] relabel in
private theorem after_casts (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateCasts.Ready seq s) (logs : CandidateAttention.LogSumExp s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (CandidateCasts.offset seq + 25) 84) s t ∧ Ready seq t := by
  let M := backend rest
  let names := sourceMap seq
  let seed := relabel names.symm s
  have lse := CandidateGradientNormalizeWords.normalizers seed
    (source_memory (names := names) (by cases seq <;> decide +kernel) logs)
  obtain ⟨a, scores, delta, prob, loaded⟩ := CandidateDeltas.execute rest seq seed (load seq casts) lse
  obtain ⟨t, adjoint, words⟩ := weight_adjoints rest seq a loaded delta prob
  let mid := relabel names a
  have after : relabel names.symm mid = a := relabel_inverse names.symm a
  have first : Trace M limits (slice targetBody (CandidateCasts.offset seq + 25) 61) s mid := by
    cases seq
    · exact FirstWeightSource.Scores.transport M s a scores
    · exact SecondWeightSource.Scores.transport M s a scores
  have second : Trace M limits (slice targetBody (CandidateCasts.offset seq + 86) 23) mid (relabel names t) := by
    have run : Trace M former (slice donorBody (weightStart seq) 23) (relabel names.symm mid) t := after ▸ adjoint
    cases seq
    · exact FirstWeightSource.Weight.transport M mid t run
    · exact SecondWeightSource.Weight.transport M mid t run
  exact ⟨relabel names t, pin (first.concat second) (partition seq),
    ⟨target_memory (names := names) rfl words.key, target_memory (names := names) rfl words.value⟩⟩

private theorem layout (seq : Sequence) :
    slice targetBody (CandidateCasts.offset seq) 25 ++
        slice targetBody (CandidateCasts.offset seq + 25) 84 =
      slice targetBody (CandidateCasts.offset seq) 109 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (operands : CandidateProjections.Ready s) (heads : local_mla_fa4_absorb_lseonly_dx.ForwardHeadValues.Output s)
    (logs : CandidateAttention.LogSumExp s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (CandidateCasts.offset seq) 109) s t ∧ Ready seq t := by
  obtain ⟨a, widen, casts⟩ := CandidateCasts.execute rest seq s operands heads
  obtain ⟨t, ran, ready⟩ := after_casts rest seq a casts (keep widen (by cases seq <;> decide +kernel) logs)
  exact ⟨t, pin (widen.concat ran) (layout seq), ready⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateAdjoints

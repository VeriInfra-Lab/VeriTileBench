import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.QueryAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.HeadAdjoints
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head32)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScoreSource (body limits slice)
open CandidateScores (backend)
open CandidateProjections (keep)
open CandidateAdjointNarrow (input output)
open CandidateGradientCastPass (port WideZeros)
open CandidateDeltas (Delta Rebuilt)
open CandidateInputAdjoint
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 9000000

theorem query (rest : Algebra Word) (seq : Sequence) (s : State Word) (delta : Delta seq s)
    (key : Head32 s (port seq .key) 196608 Bool.false) :
    ∃ t, Trace (backend rest) limits (slice body (QueryPass.offset seq) 14) s t ∧
      MemoryAs t (output seq .query) 196608 (fun _ => bf plus16) := by
  obtain ⟨a, dot, word⟩ := QueryAdjoint.execute rest seq s delta key
  have seed : MemoryAs a (input seq .queryScale) 196608 (fun _ => fp zero32) := by cases seq <;> exact word
  obtain ⟨b, scale, scaled⟩ := CandidateAdjointNarrow.execute rest seq .queryScale a seed
  have narrow : MemoryAs b (input seq .query) 196608 (fun _ => fp zero32) := by cases seq <;> exact scaled
  obtain ⟨t, cast, result⟩ := CandidateAdjointNarrow.execute rest seq .query b narrow
  exact ⟨t, pin (dot.concat (scale.concat cast)) (by cases seq <;> rfl), result⟩

theorem keyValue (rest : Algebra Word) (seq : Sequence) (s : State Word) (delta : Delta seq s)
    (queryHead : Head32 s (port seq .query) 196608 Bool.true) (reconstructed : Rebuilt seq s)
    (gradient : WideZeros s seq .upstream) :
    ∃ t, Trace (backend rest) limits (slice body (KeyPass.offset seq) 23) s t ∧
      MemoryAs t (output seq .key) 196608 (fun _ => bf plus16) ∧ MemoryAs t (output seq .value) 131072 (fun _ => bf plus16) := by
  obtain ⟨a, dot, word⟩ := KeyAdjoint.execute rest seq s delta queryHead
  have seed : MemoryAs a (input seq .keyScale) 196608 (fun _ => fp zero32) := by cases seq <;> exact word
  obtain ⟨b, scale, scaled⟩ := CandidateAdjointNarrow.execute rest seq .keyScale a seed
  have narrow : MemoryAs b (input seq .key) 196608 (fun _ => fp zero32) := by cases seq <;> exact scaled
  obtain ⟨c, cast, key⟩ := CandidateAdjointNarrow.execute rest seq .key b narrow
  have throughKey := dot.concat (scale.concat cast)
  obtain ⟨d, vd, v⟩ := ValuePass.execute rest seq c
    (keep throughKey (by cases seq <;> decide +kernel) reconstructed)
    (keep throughKey (by cases seq <;> decide +kernel) gradient)
  have seedV : MemoryAs d (input seq .value) 131072 (fun _ => fp zero32) := by cases seq <;> exact v
  obtain ⟨t, narrowed, value⟩ := CandidateAdjointNarrow.execute rest seq .value d seedV
  exact ⟨t, pin (dot.concat (scale.concat (cast.concat (vd.concat narrowed)))) (by cases seq <;> rfl),
    keep (vd.concat narrowed) (by cases seq <;> decide +kernel) key, value⟩
#axiomsClean query
#axiomsClean keyValue
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.HeadAdjoints

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardTrig
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardRotary

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (negate_positive_zero)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 19000000

private abbrev bounds := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_nonabsorb_fwd.SourceLayout.candidate
private abbrev part (i n : Nat) := (body.drop i).take n
abbrev Angles (s : State Word) :=
  MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))

private theorem query_layout :
    part 211 20 ++ (part 231 5 ++ (part 236 5 ++ (part 241 5 ++
      (part 246 5 ++ part 251 5)))) = part 211 45 := rfl

attribute [local irreducible] local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryOdd.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryExchange.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryDirect.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryCross.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryAdd.evaluate in
theorem query (rest : Algebra Word) (s : State Word)
    (angles : Angles s)
    (projected : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))) :
    ∃ t, Trace (backend rest) bounds (part 211 45) s t ∧
      ZeroMemory t "candidate_vadd_4" 131072 ∧ Angles t := by
  let M := primitive rest
  obtain ⟨start, trig, cosine, sine⟩ := StandardTrig.query rest s angles
  have trig : Trace (backend rest) bounds (part 211 20) s start := trig
  let a := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryOdd.evaluate M 65536 start).val
  have r0 : Trace (backend rest) bounds (part 231 5) start a :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryOdd.trace M 65536 start bounds (by decide) (by decide +kernel) (by decide +kernel)) (by rfl)
  let b := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryExchange.evaluate M 131072 a).val
  have r1 : Trace (backend rest) bounds (part 236 5) a b :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryExchange.trace M 131072 a bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let c := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryDirect.evaluate M 131072 b).val
  have r2 : Trace (backend rest) bounds (part 241 5) b c :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryDirect.trace M 131072 b bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let d := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryCross.evaluate M 131072 c).val
  have r3 : Trace (backend rest) bounds (part 246 5) c d :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryCross.trace M 131072 c bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let t := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryAdd.evaluate M 131072 d).val
  have r4 : Trace (backend rest) bounds (part 251 5) d t :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.QueryAdd.trace M 131072 d bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  have proj := keep trig (by decide +kernel) projected
  have neg := StandardRotationWords.Query.odd M 65536 start (by decide)
    (negate_positive_zero (withSincos rest)) proj
  have ex := StandardRotationWords.Query.exchange M 131072 a (by decide) neg
    (keep r0 (by decide +kernel) proj)
  have cWord := StandardRotationWords.Query.direct M 131072 b (by decide)
    (keep (r0.concat r1) (by decide +kernel) proj) StandardTrig.cosWord
    (keep (r0.concat r1) (by decide +kernel) cosine)
    (fun i _ => StandardTrig.cosine_finite i)
  have sWord := StandardRotationWords.Query.cross M 131072 c (by decide)
    (keep r2 (by decide +kernel) ex) StandardTrig.sinWord
    (keep (r0.concat (r1.concat r2)) (by decide +kernel) sine)
    (fun i _ => StandardTrig.sine_finite i)
  have v := StandardRotationWords.Query.sum M 131072 d (by decide)
    (zero_keep r3 (by decide +kernel) cWord) sWord
  have ran := pin (trig.concat (r0.concat (r1.concat (r2.concat (r3.concat r4))))) query_layout
  exact ⟨t, ran, v, keep ran (by decide +kernel) angles⟩

#axiomsClean query

private theorem key_layout :
    part 256 20 ++ (part 276 5 ++ (part 281 5 ++ (part 286 5 ++
      (part 291 5 ++ part 296 5)))) = part 256 45 := rfl

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyOdd.evaluate local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyExchange.evaluate local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyDirect.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyCross.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyAdd.evaluate in
theorem key (rest : Algebra Word) (s : State Word)
    (angles : Angles s)
    (projected : MemoryAs s "candidate_vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    ∃ t, Trace (backend rest) bounds (part 256 45) s t ∧
      ZeroMemory t "candidate_vadd_5" 16384 := by
  let M := primitive rest
  obtain ⟨start, trig, cosine, sine⟩ := StandardTrig.key rest s angles
  have trig : Trace (backend rest) bounds (part 256 20) s start := trig
  let a := (local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyOdd.evaluate M 8192 start).val
  have r0 : Trace (backend rest) bounds (part 276 5) start a :=
    pin (local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyOdd.trace M 8192 start bounds (by decide) (by decide +kernel) (by decide +kernel)) (by rfl)
  let b := (local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyExchange.evaluate M 16384 a).val
  have r1 : Trace (backend rest) bounds (part 281 5) a b :=
    pin (local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyExchange.trace M 16384 a bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let c := (local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyDirect.evaluate M 16384 b).val
  have r2 : Trace (backend rest) bounds (part 286 5) b c :=
    pin (local_mla_fa4_te_rope_nonabsorb_fwd.CandidateKeyRotationCode.KeyDirect.trace M 16384 b bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let d := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyCross.evaluate M 16384 c).val
  have r3 : Trace (backend rest) bounds (part 291 5) c d :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyCross.trace M 16384 c bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let t := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyAdd.evaluate M 16384 d).val
  have r4 : Trace (backend rest) bounds (part 296 5) d t :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyAdd.trace M 16384 d bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  have proj := keep trig (by decide +kernel) projected
  have neg := StandardRotationWords.Key.odd M 8192 start (by decide)
    (negate_positive_zero (withSincos rest)) proj
  have ex := StandardRotationWords.Key.exchange M 16384 a (by decide) neg
    (keep r0 (by decide +kernel) proj)
  have cWord := StandardRotationWords.Key.direct M 16384 b (by decide)
    (keep (r0.concat r1) (by decide +kernel) proj) StandardTrig.cosWord
    (keep (r0.concat r1) (by decide +kernel) cosine)
    (fun i _ => StandardTrig.cosine_finite i)
  have sWord := StandardRotationWords.Key.cross M 16384 c (by decide)
    (keep r2 (by decide +kernel) ex) StandardTrig.sinWord
    (keep (r0.concat (r1.concat r2)) (by decide +kernel) sine)
    (fun i _ => StandardTrig.sine_finite i)
  have v := StandardRotationWords.Key.sum M 16384 d (by decide)
    (zero_keep r3 (by decide +kernel) cWord) sWord
  have ran := pin (trig.concat (r0.concat (r1.concat (r2.concat (r3.concat r4))))) key_layout
  exact ⟨t, ran, v⟩

#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardRotary

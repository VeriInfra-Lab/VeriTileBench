import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.AngleTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardTrig
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyRotary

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

open local_mla_fa4_te_rope_nonabsorb_wgrad
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 19000000

private abbrev bounds := local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev part (i n : Nat) := (body.drop i).take n
abbrev Angles (s : State Word) :=
  MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))

private theorem key_layout :
    part 256 20 ++ (part 276 5 ++ (part 281 5 ++ (part 286 5 ++
      (part 291 5 ++ part 296 5)))) = part 256 45 := rfl

attribute [local irreducible] local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyOdd.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyExchange.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyDirect.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyCross.evaluate local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyAdd.evaluate in
theorem key (rest : Algebra Word) (s : State Word)
    (angles : Angles s)
    (projected : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (backend rest) bounds (part 256 45) s t ∧
      ZeroMemory t "candidate_vadd_5" 16384 := by
  let M := primitive rest
  obtain ⟨start, trig, cosine, sine⟩ := StandardTrig.key rest s angles
  have trig : Trace (backend rest) bounds (part 256 20) s start := AngleTrace.key trig
  let a := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyOdd.evaluate M 8192 start).val
  have r0 : Trace (backend rest) bounds (part 276 5) start a :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyOdd.trace M 8192 start bounds (by decide) (by decide +kernel) (by decide +kernel)) (by rfl)
  let b := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyExchange.evaluate M 16384 a).val
  have r1 : Trace (backend rest) bounds (part 281 5) a b :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyExchange.trace M 16384 a bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let c := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyDirect.evaluate M 16384 b).val
  have r2 : Trace (backend rest) bounds (part 286 5) b c :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyDirect.trace M 16384 b bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let d := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyCross.evaluate M 16384 c).val
  have r3 : Trace (backend rest) bounds (part 291 5) c d :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyCross.trace M 16384 c bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  let t := (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyAdd.evaluate M 16384 d).val
  have r4 : Trace (backend rest) bounds (part 296 5) d t :=
    pin (local_mla_fa4_te_rope_absorb_fwd.CandidateRotationCode.KeyAdd.trace M 16384 d bounds (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by rfl)
  have proj := keep trig (by decide +kernel) projected
  have neg := local_mla_fa4_te_rope_absorb_dx.RotationWords.Key.odd M 8192 start (by decide)
    (negate_positive_zero (withSincos rest)) proj
  have ex := local_mla_fa4_te_rope_absorb_dx.RotationWords.Key.exchange M 16384 a (by decide) neg
    (keep r0 (by decide +kernel) proj)
  have cWord := local_mla_fa4_te_rope_absorb_dx.RotationWords.Key.direct M 16384 b (by decide)
    (keep (r0.concat r1) (by decide +kernel) proj) StandardTrig.cosWord
    (keep (r0.concat r1) (by decide +kernel) cosine)
    (fun i _ => StandardTrig.cosine_finite i)
  have sWord := local_mla_fa4_te_rope_absorb_dx.RotationWords.Key.cross M 16384 c (by decide)
    (keep r2 (by decide +kernel) ex) StandardTrig.sinWord
    (keep (r0.concat (r1.concat r2)) (by decide +kernel) sine)
    (fun i _ => StandardTrig.sine_finite i)
  have v := local_mla_fa4_te_rope_absorb_dx.RotationWords.Key.sum M 16384 d (by decide)
    (zero_keep r3 (by decide +kernel) cWord) sWord
  have ran := pin (trig.concat (r0.concat (r1.concat (r2.concat (r3.concat r4))))) key_layout
  exact ⟨t, ran, v⟩

#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyRotary

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSuffix

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.ReferenceLogitTrace

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane initialLatent oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA (nan32)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.AttentionPrefixFrame (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 21000000

abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev body := local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.referenceBody

private abbrev narrow (word : FP.Value .fp32) := FP.cast .bf16 .ieeeValue word

private theorem finite_angle (shifted : Bool) (i : Nat) :
    ∃ x, (ReferenceAnglesRun.firstRow shifted i).toRat? = some x :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles shifted ⟨i % 32, Nat.mod_lt _ (by decide)⟩)

private theorem layout (shifted : Bool) :
    (((body shifted).drop 195).take 106) ++ ((((body shifted).drop 301).take 8) ++
      ((((body shifted).drop 309).take 35) ++ ((((body shifted).drop 344).take 35) ++
      ((((body shifted).drop 379).take 10) ++ ((((body shifted).drop 389).take 4) ++
      ((((body shifted).drop 393).take 26) ++ ((body shifted).drop 419).take 5)))))) =
    ((body shifted).drop 195).take 229 := by cases shifted <;> rfl

private theorem cast_code (shifted : Bool) :
    (ReferenceValue.Convert.code 131072).surfaceBody = ((body shifted).drop 419).take 5 :=
  ReferenceValue.Convert.source shifted

attribute [local irreducible] SourceLayout.referenceBody ReferenceValue.Convert.evaluate in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (packed : Prepared "" s)
    (cosWords : MemoryAs s "vto_copy_17" 32 (fun i =>
      bf (narrow (TrigonometricProfile.cosine (ReferenceAnglesRun.firstRow shifted i)))))
    (sinWords : MemoryAs s "vto_copy_18" 32 (fun i =>
      bf (narrow (TrigonometricProfile.sine (ReferenceAnglesRun.firstRow shifted i)))))
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (backend rest) limits (((body shifted).drop 195).take 229) s t ∧
      t.mem "vsoftmax" 0 = fp nan32 := by
  let m := TrigonometricProfile.primitive rest
  let base := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile
    (TrigonometricProfile.withSincos rest)
  let angle := ReferenceAnglesRun.firstRow shifted
  let cosine (i : Nat) := narrow (TrigonometricProfile.cosine (angle i))
  let sine (i : Nat) := narrow (TrigonometricProfile.sine (angle i))
  have cosFinite (i : Nat) (_ : i < 32) :
      ∃ sign magnitude, (cosine i).decode = .finite sign magnitude := by
    obtain ⟨q, word⟩ := finite_angle shifted i
    exact TrigonometricProfile.cosine_finite word
  have sinFinite (i : Nat) (_ : i < 32) :
      ∃ sign magnitude, (sine i).decode = .finite sign magnitude := by
    obtain ⟨q, word⟩ := finite_angle shifted i
    exact TrigonometricProfile.sine_finite word
  obtain ⟨d, runD, projected⟩ := ProjectedRun.reference m shifted s divisor packed
  obtain ⟨e, runE, _, keyValues⟩ := ReferenceKeyHeads.execute m shifted limits d projected.normalized projected.keyHeads
    (by cases shifted <;> decide +kernel) (by cases shifted <;> decide +kernel) (by cases shifted <;> decide +kernel)
  have untilE := runD.concat runE
  have cosE := keep untilE (by cases shifted <;> decide +kernel) cosWords
  have sinE := keep untilE (by cases shifted <;> decide +kernel) sinWords
  have queryE := keep runE (by cases shifted <;> decide +kernel) projected.query
  have query0 : MemoryAs e "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    fun i hi => queryE i (hi.trans (by decide : 192 < 196608))
  obtain ⟨f, runF, qRotated, _⟩ :=
    ReferenceRotationRun.Query.execute rest shifted e query0 cosine sine cosE sinE cosFinite sinFinite
  have latentF := keep (runE.concat runF) (by cases shifted <;> decide +kernel) projected.latent
  have latent0 : MemoryAs f "vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))) :=
    fun i hi => latentF i (hi.trans (by decide : 576 < 73728))
  obtain ⟨g, runG, kRotated, kFrame⟩ := ReferenceRotationRun.Key.execute rest shifted f latent0 cosine sine
    (keep runF (by cases shifted <;> decide +kernel) cosE)
    (keep runF (by cases shifted <;> decide +kernel) sinE) cosFinite sinFinite
  have readyQ : ZeroMemory g "vcat_5" 64 := by
    intro i hi
    obtain ⟨sign, word⟩ := qRotated i hi
    exact ⟨sign, (kFrame "vcat_5" i (by intro which; cases which <;> decide)).trans word⟩
  have queryG := keep (runF.concat runG) (by cases shifted <;> decide +kernel) query0
  have keyG := keep (runF.concat runG) (by cases shifted <;> decide +kernel) keyValues
  obtain ⟨t, runH, qFirst, kFirst⟩ := ReferenceHeadConcat.execute m shifted g queryG
    (fun i hi => keyG i (hi.trans (by decide : 192 < 262144))) readyQ kRotated

  have afterMask := runD.concat (runE.concat (runF.concat (runG.concat runH)))
  obtain ⟨u, scoreRun, scores⟩ := ReferenceScore.execute m shifted t limits qFirst kFirst
    (by cases shifted <;> decide +kernel) (by cases shifted <;> decide +kernel) (by cases shifted <;> decide +kernel)
  obtain ⟨v, logitRun, probability⟩ := ReferenceLogits.execute base shifted u scores
    (keep scoreRun (by cases shifted <;> decide +kernel) (keep afterMask (by cases shifted <;> decide +kernel) mask))

  let w := ReferenceValue.Convert.evaluate m 131072 v
  have cast : Trace (backend rest) limits (((body shifted).drop 419).take 5) v w.val :=
    pin ⟨w.property, ReferenceValue.Convert.safe m 131072 v limits
      (by cases shifted <;> decide +kernel) (by decide) (by cases shifted <;> decide +kernel)⟩ (cast_code shifted)
  have after := keep cast (by cases shifted <;> decide +kernel) probability
  have ran := pin (runD.concat (runE.concat (runF.concat (runG.concat (runH.concat (scoreRun.concat (logitRun.concat cast))))))) (layout shifted)
  exact ⟨w.val, ran, after 0 (by decide)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.ReferenceLogitTrace

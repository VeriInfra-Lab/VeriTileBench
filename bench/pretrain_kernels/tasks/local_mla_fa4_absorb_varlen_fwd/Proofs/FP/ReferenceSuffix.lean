import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceHeadConcat

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceExecution
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.ReferenceSuffix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp nan16 headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open ReferenceHeadConcat (HeadOrigin)
open CandidateRotationWords (ZeroMemory)
open AttentionPrefixFrame (keep extend)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev body := SourceLayout.referenceBody
private abbrev narrow (x : FP.Value .fp32) := FP.cast .bf16 .ieeeValue x


private theorem finite_angle (i : Nat) :
    ∃ x, (ReferenceAnglesRun.firstRow Bool.false i).toRat? = some x :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles Bool.false ⟨i % 32, Nat.mod_lt _ (by decide)⟩)


structure Normalized (s : State Word) : Prop where
  probabilities : MemoryAs s "vsoftmax" 128 (fun _ => fp nan32)
  values : MemoryAs s "vmm_3" 262144 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

private theorem layout :
    ((body Bool.false).drop 157).take 38 ++
      (((body Bool.false).drop 195).take 106 ++ (((body Bool.false).drop 301).take 8 ++
      (((body Bool.false).drop 309).take 35 ++ (((body Bool.false).drop 344).take 35 ++
      (((body Bool.false).drop 379).take 10 ++ (((body Bool.false).drop 389).take 4 ++
      ((body Bool.false).drop 393).take 26)))))) =
    ((body Bool.false).drop 157).take 262 := rfl

private theorem full_layout :
    ((body Bool.false).drop 157).take 262 ++ ((body Bool.false).drop 419).take 21 =
    (body Bool.false).drop 157 := rfl
attribute [local irreducible] SourceLayout.referenceBody in
theorem normalize (rest : Algebra Word) (s : State Word)
    (divisor : (TrigonometricProfile.backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (packed : Prepared "" s)
    (cosWords : MemoryAs s "vto_copy_17" 32 (fun i =>
      bf (narrow (TrigonometricProfile.cosine (ReferenceAnglesRun.firstRow Bool.false i)))))
    (sinWords : MemoryAs s "vto_copy_18" 32 (fun i =>
      bf (narrow (TrigonometricProfile.sine (ReferenceAnglesRun.firstRow Bool.false i))))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits (((body Bool.false).drop 157).take 262) s t ∧
      Normalized t := by
  let shifted := Bool.false
  let m := TrigonometricProfile.primitive rest
  let base := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile
    (TrigonometricProfile.withSincos rest)
  let angle := ReferenceAnglesRun.firstRow shifted
  let cosine (i : Nat) := narrow (TrigonometricProfile.cosine (angle i))
  let sine (i : Nat) := narrow (TrigonometricProfile.sine (angle i))
  have cosFinite (i : Nat) (_ : i < 32) :
      ∃ sign magnitude, (cosine i).decode = .finite sign magnitude := by
    obtain ⟨q, word⟩ := finite_angle i
    exact TrigonometricProfile.cosine_finite word
  have sinFinite (i : Nat) (_ : i < 32) :
      ∃ sign magnitude, (sine i).decode = .finite sign magnitude := by
    obtain ⟨q, word⟩ := finite_angle i
    exact TrigonometricProfile.sine_finite word
  obtain ⟨c, runC, mask⟩ := ReferenceMaskRun.execute rest shifted s
  have prepared : Prepared "" c :=
    ⟨keep runC (by decide +kernel) packed.tokens,
      keep runC (by decide +kernel) packed.queryWeight, keep runC (by decide +kernel) packed.queryGain,
      keep runC (by decide +kernel) packed.queryHeads, keep runC (by decide +kernel) packed.keyWeight,
      keep runC (by decide +kernel) packed.keyGain, keep runC (by decide +kernel) packed.keyHeads,
      keep runC (by decide +kernel) packed.outputWeight⟩
  obtain ⟨d, runD, projected⟩ := ProjectedRun.reference m shifted c divisor prepared
  obtain ⟨e, runE, _, keyValues⟩ := ReferenceKeyHeads.execute m shifted limits d projected.normalized projected.keyHeads
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have untilE := runC.concat (runD.concat runE)
  have cosE := keep untilE (by decide +kernel) cosWords
  have sinE := keep untilE (by decide +kernel) sinWords
  have queryE := keep runE (by decide +kernel) projected.query
  have query0 : MemoryAs e "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    fun i hi => queryE i (hi.trans (by decide : 192 < 196608))
  obtain ⟨f, runF, qRotated, _⟩ :=
    ReferenceRotationRun.Query.execute rest shifted e query0 cosine sine cosE sinE cosFinite sinFinite
  have latentF := keep (runE.concat runF) (by decide +kernel) projected.latent
  have latent0 : MemoryAs f "vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))) :=
    fun i hi => latentF i (hi.trans (by decide : 576 < 73728))
  obtain ⟨g, runG, kRotated, kFrame⟩ := ReferenceRotationRun.Key.execute rest shifted f latent0 cosine sine
    (keep runF (by decide +kernel) cosE)
    (keep runF (by decide +kernel) sinE) cosFinite sinFinite
  have readyQ : ZeroMemory g "vcat_5" 64 := by
    intro i hi
    obtain ⟨sign, word⟩ := qRotated i hi
    exact ⟨sign, (kFrame "vcat_5" i (by intro which; cases which <;> decide)).trans word⟩
  have queryG := keep (runF.concat runG) (by decide +kernel) query0
  have keyG := keep (runF.concat runG) (by decide +kernel) keyValues
  obtain ⟨t, runH, qFirst, kFirst⟩ := ReferenceHeadConcat.execute m shifted g queryG
    (fun i hi => keyG i (hi.trans (by decide : 192 < 262144))) readyQ kRotated

  have afterMask := runD.concat (runE.concat (runF.concat (runG.concat runH)))
  have afterProject := runE.concat (runF.concat (runG.concat runH))
  have afterKey := runF.concat (runG.concat runH)
  obtain ⟨u, scoreRun, scores⟩ := ReferenceScore.execute m shifted t limits qFirst kFirst
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v, logitRun, probability⟩ := ReferenceLogits.execute base shifted u scores
    (keep scoreRun (by decide +kernel) (keep afterMask (by decide +kernel) mask))
  have scored := scoreRun.concat logitRun

  exact ⟨v, TraceSources.pin
    (runC.concat (runD.concat (runE.concat (runF.concat (runG.concat (runH.concat scored)))))) layout,
    ⟨probability, keep scored (by decide +kernel) (keep afterKey (by decide +kernel) keyValues),
      keep scored (by decide +kernel) (keep afterProject (by decide +kernel) projected.outputWeight)⟩⟩

attribute [local irreducible] SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (s : State Word)
    (divisor : (TrigonometricProfile.backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (packed : Prepared "" s)
    (cosWords : MemoryAs s "vto_copy_17" 32 (fun i =>
      bf (narrow (TrigonometricProfile.cosine (ReferenceAnglesRun.firstRow Bool.false i)))))
    (sinWords : MemoryAs s "vto_copy_18" 32 (fun i =>
      bf (narrow (TrigonometricProfile.sine (ReferenceAnglesRun.firstRow Bool.false i))))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body Bool.false).drop 157) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let m := TrigonometricProfile.primitive rest
  obtain ⟨a, ran, values⟩ := normalize rest s divisor packed cosWords sinWords
  obtain ⟨t, last, result⟩ := ReferenceValue.execute m Bool.false a (values.probabilities 0 (by decide))
    values.values values.outputWeight
  exact ⟨t, TraceSources.pin (ran.concat last) full_layout, result⟩

#axiomsClean normalize
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.ReferenceSuffix

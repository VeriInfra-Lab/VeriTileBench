import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectedRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceHeadConcat

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceAttentionPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open ReferenceHeadConcat (HeadOrigin)
open CandidateRotationWords (ZeroMemory)
open AttentionPrefixFrame (keep extend)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.referenceBody
private abbrev narrow (x : FP.Value .fp32) := FP.cast .bf16 .ieeeValue x

structure Result (s : State Word) : Prop where
  mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))
  keyValue : MemoryAs s "vmm_3" 262144 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)
  query : HeadOrigin s "vcat_7" Bool.true
  key : HeadOrigin s "vcat_8" Bool.false

private theorem ready_projection {M : Algebra Word} {s t : State Word} (shifted : Bool)
    (anglesMask : Trace M limits ((body shifted).drop 80 |>.take 115) s t)
    (data : Prepared "" s) : Prepared "" t where
  tokens := keep anglesMask (by cases shifted <;> decide +kernel) data.tokens
  queryWeight := keep anglesMask (by cases shifted <;> decide +kernel) data.queryWeight
  queryGain := keep anglesMask (by cases shifted <;> decide +kernel) data.queryGain
  queryHeads := keep anglesMask (by cases shifted <;> decide +kernel) data.queryHeads
  keyWeight := keep anglesMask (by cases shifted <;> decide +kernel) data.keyWeight
  keyGain := keep anglesMask (by cases shifted <;> decide +kernel) data.keyGain
  keyHeads := keep anglesMask (by cases shifted <;> decide +kernel) data.keyHeads
  outputWeight := keep anglesMask (by cases shifted <;> decide +kernel) data.outputWeight

private theorem finite_angle (shifted : Bool) (i : Nat) :
    ∃ x, (ReferenceAnglesRun.firstRow shifted i).toRat? = some x :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles shifted ⟨i % 32, Nat.mod_lt _ (by decide)⟩)

private theorem angle_mask_partition (shifted : Bool) :
    ((body shifted).drop 80).take 47 ++
      (((body shifted).drop 127).take 30 ++ ((body shifted).drop 157).take 38) =
      ((body shifted).drop 80).take 115 := by
  cases shifted <;> rfl

attribute [local irreducible] SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (TrigonometricProfile.backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (input : Inputs s) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).take 389) s t ∧ Result t := by
  let m := TrigonometricProfile.primitive rest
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
  obtain ⟨p, runP, prepared⟩ := ProjectionRun.original shifted (TrigonometricProfile.withSincos rest) s input
  obtain ⟨a, runA, angles⟩ := ReferenceAnglesRun.execute rest shifted p
  obtain ⟨b, runB, cosWords, sinWords⟩ := ReferenceTrigonometry.execute rest shifted a angles
  obtain ⟨c, runC, mask⟩ := ReferenceMaskRun.execute rest shifted b
  have middle := TraceSources.pin (runA.concat (runB.concat runC)) (angle_mask_partition shifted)
  obtain ⟨d, runD, projected⟩ := ProjectedRun.reference m shifted c divisor (ready_projection shifted middle prepared)
  obtain ⟨e, runE, _, keyValues⟩ := ReferenceKeyHeads.execute m shifted limits d projected.normalized projected.keyHeads
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cos0 : MemoryAs b "vto_copy_17" 32 (fun i => bf (cosine i)) :=
    fun i hi => cosWords i (hi.trans (by decide : 32 < 64))
  have sin0 : MemoryAs b "vto_copy_18" 32 (fun i => bf (sine i)) :=
    fun i hi => sinWords i (hi.trans (by decide : 32 < 64))
  have untilE := runC.concat (runD.concat runE)
  have cosE := keep untilE (by cases shifted <;> decide +kernel) cos0
  have sinE := keep untilE (by cases shifted <;> decide +kernel) sin0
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
  have afterProject := runE.concat (runF.concat (runG.concat runH))
  have afterKey := runF.concat (runG.concat runH)
  have at195 := extend 80 115 runP middle
  have at301 := extend 195 106 at195 runD
  have at309 := extend 301 8 at301 runE
  have at344 := extend 309 35 at309 runF
  have at379 := extend 344 35 at344 runG
  exact ⟨t, extend 379 10 at379 runH,
    { mask := keep afterMask (by cases shifted <;> decide +kernel) mask
      keyValue := keep afterKey (by cases shifted <;> decide +kernel) keyValues
      outputWeight := keep afterProject (by cases shifted <;> decide +kernel) projected.outputWeight
      query := qFirst
      key := kFirst }⟩

#axiomsClean finite_angle
#axiomsClean ready_projection
#axiomsClean angle_mask_partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceAttentionPrefix

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceAnglesRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceTrigonometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open TrigonometricStage (word)
open TrigonometricRun (preserve)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.referenceBody
private abbrev noRename : Renaming := ⟨Equiv.refl RegName, Equiv.refl RegionName⟩

private theorem cosine_cast_source (shifted : Bool) :
    ProgramCorrespondence noRename (TrigonometricPrecision.code 8192 "vmul_9" "vto_copy_17" Bool.true).surfaceBody
      ((body shifted).drop 147 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

private theorem partition (shifted : Bool) :
    TrigonometricStage.sourceCode shifted .referenceCosine ++
      (((body shifted).drop 132).take 5 ++
        (TrigonometricStage.sourceCode shifted .referenceSine ++
          (((body shifted).drop 142).take 5 ++
            (((body shifted).drop 147).take 5 ++ ((body shifted).drop 152).take 5)))) =
      ((body shifted).drop 127).take 30 := by
  cases shifted <;> rfl

private theorem angle_available (shifted : Bool) (i : Nat) :
    ∃ q, (ReferenceAnglesRun.firstRow shifted i).toRat? = some q :=
  Option.isSome_iff_exists.mp (CandidatePosition.finite_angles shifted ⟨i % 32, Nat.mod_lt _ (by decide)⟩)

private abbrev narrow (x : FP.Value .fp32) := FP.cast .bf16 .ieeeValue x

theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (angles : MemoryAs s "vcat_1" 64 (fun i => fp (ReferenceAnglesRun.firstRow shifted i))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 127 |>.take 30) s t ∧
      MemoryAs t "vto_copy_17" 64 (fun i => bf (narrow (word .referenceCosine (ReferenceAnglesRun.firstRow shifted i)))) ∧
      MemoryAs t "vto_copy_18" 64 (fun i => bf (narrow (word .referenceSine (ReferenceAnglesRun.firstRow shifted i)))) := by
  let angle := ReferenceAnglesRun.firstRow shifted
  let cosine (i : Nat) := word .referenceCosine (angle i)
  let sine (i : Nat) := word .referenceSine (angle i)
  obtain ⟨a, ca, cw, caFrame⟩ := TrigonometricRun.trig rest shifted .referenceCosine s angle angles
    (by decide +kernel) (by decide +kernel)
  obtain ⟨b, cb, cosScale, cbFrame⟩ := TrigonometricRun.precision rest "vcos" "vmul_9" Bool.false a
    cosine cw (fun _ i _ => by
      obtain ⟨q, h⟩ := angle_available shifted i
      exact TrigonometricRun.word_finite .referenceCosine h)
    (by decide +kernel) (by decide +kernel)
    ((body shifted).drop 132 |>.take 5) (TrigonometricPrecision.names 27) rfl
    (TrigonometricPrecision.reference_cosine_scale shifted)
  have angleA := preserve caFrame (r := "vcat_1") (by decide) angles
  have angleB := preserve cbFrame (r := "vcat_1") (by decide) angleA
  obtain ⟨c, sc, sw, scFrame⟩ := TrigonometricRun.trig rest shifted .referenceSine b angle angleB
    (by decide +kernel) (by decide +kernel)
  obtain ⟨d, sd, sinScale, sdFrame⟩ := TrigonometricRun.precision rest "vsin" "vmul_10" Bool.false c
    sine sw (fun _ i _ => by
      obtain ⟨q, h⟩ := angle_available shifted i
      exact TrigonometricRun.word_finite .referenceSine h)
    (by decide +kernel) (by decide +kernel)
    ((body shifted).drop 142 |>.take 5) (TrigonometricPrecision.names 29) rfl
    (TrigonometricPrecision.reference_sine_scale shifted)
  have cosineC := preserve scFrame (r := "vmul_9") (by decide) cosScale
  have cosineD := preserve sdFrame (r := "vmul_9") (by decide) cosineC
  have impossible : Bool.true = Bool.false → False := by intro bad; cases bad
  obtain ⟨e, ce, cosCast, ceFrame⟩ := TrigonometricRun.precision rest "vmul_9" "vto_copy_17" Bool.true d
    cosine cosineD (fun bad => (impossible bad).elim) (by decide +kernel) (by decide +kernel)
    ((body shifted).drop 147 |>.take 5) noRename rfl (cosine_cast_source shifted)
  have sineE := preserve ceFrame (r := "vmul_10") (by decide) sinScale
  obtain ⟨t, st, sinCast, stFrame⟩ := TrigonometricRun.precision rest "vmul_10" "vto_copy_18" Bool.true e
    sine sineE (fun bad => (impossible bad).elim) (by decide +kernel) (by decide +kernel)
    ((body shifted).drop 152 |>.take 5) (TrigonometricPrecision.names 31) rfl
    (TrigonometricPrecision.reference_sine_cast shifted)
  have trace := ca.concat (cb.concat (sc.concat (sd.concat (ce.concat st))))
  have complete : Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 127 |>.take 30) s t :=
    Eq.mp (congrArg (fun code => Trace (TrigonometricProfile.backend rest) limits code s t) (partition shifted)) trace
  exact ⟨t, complete, preserve stFrame (by decide) cosCast, sinCast⟩

#axiomsClean cosine_cast_source
#axiomsClean partition
#axiomsClean angle_available
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceTrigonometry

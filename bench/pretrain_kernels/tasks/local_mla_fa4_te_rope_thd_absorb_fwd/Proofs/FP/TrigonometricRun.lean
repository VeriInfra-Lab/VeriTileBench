import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricStage
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricPrecision
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 17000000

private abbrev limits := BufferBounds.bounds

def PreservesOtherRegions (output : RegionName) (before after : State Word) : Prop :=
  ∀ r i, r ≠ output → after.mem r i = before.mem r i

theorem preserve {s t : State Word} {output r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (frame : PreservesOtherRegions output s t) (outside : r ≠ output)
    (before : MemoryAs s r n words) : MemoryAs t r n words := by
  intro i hi
  exact (frame r i outside).trans (before i hi)

private theorem pin {M : Algebra Word} {s t : State Word} {code source : List ComputeStmt}
    (trace : Trace M limits code s t) (same : code = source) :
    Trace M limits source s t :=
  Eq.mp (congrArg (fun c => Trace M limits c s t) same) trace

theorem word_finite (stage : TrigonometricStage.Stage) {angle : FP.Value .fp32} {q : Rat}
    (finite : angle.toRat? = some q) : (TrigonometricStage.word stage angle).toRat?.isSome = Bool.true := by
  cases stage with
  | referenceCosine => exact TrigonometricProfile.cosine_word_finite finite
  | referenceSine => exact TrigonometricProfile.sine_word_finite finite
  | queryCosine => exact TrigonometricProfile.cosine_word_finite finite
  | querySine => exact TrigonometricProfile.sine_word_finite finite
  | keyCosine => exact TrigonometricProfile.cosine_word_finite finite
  | keySine => exact TrigonometricProfile.sine_word_finite finite

private theorem trig_frame (M : Algebra Word) (rows : Nat) (stage : TrigonometricStage.Stage) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ (TrigonometricStage.ports stage).output) :
    (TrigonometricStage.evaluate M rows stage s).val.mem r i = s.mem r i := by
  cases stage <;>
    (simp only [TrigonometricStage.evaluate]
     exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows _ _ _ r i (Or.inl outside))

attribute [local irreducible] TrigonometricStage.evaluate in
theorem trig (rest : Algebra Word) (shifted : Bool) (stage : TrigonometricStage.Stage) (s : State Word)
    (angles : Nat → FP.Value .fp32)
    (data : MemoryAs s (TrigonometricStage.ports stage).input 64 (fun i => fp (angles i)))
    (read : 8192 ≤ limits (TrigonometricStage.ports stage).input)
    (write : 8192 ≤ limits (TrigonometricStage.ports stage).output) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits (TrigonometricStage.sourceCode shifted stage) s t ∧
      MemoryAs t (TrigonometricStage.ports stage).output 64 (fun i => fp (TrigonometricStage.word stage (angles i))) ∧
      PreservesOtherRegions (TrigonometricStage.ports stage).output s t := by
  let m := TrigonometricProfile.primitive rest
  let t := (TrigonometricStage.evaluate m 8192 stage s).val
  have ran : Trace (TrigonometricProfile.backend rest) limits (TrigonometricStage.code 8192 stage).surfaceBody s t :=
    ⟨(TrigonometricStage.evaluate m 8192 stage s).property, TrigonometricStage.safe m 8192 stage s limits read write⟩
  exact ⟨t, pin ran (TrigonometricStage.source shifted stage),
    TrigonometricStage.first_row rest 8192 stage s (by decide) angles data, trig_frame m 8192 stage s⟩

private theorem relabel_memory (names : Renaming) (fixed : names.regions = Equiv.refl RegionName)
    (s : State Word) (r : RegionName) (i : Nat) :
    (relabel names s).mem r i = s.mem r i := by
  have cell := relabel_mem names s r i
  rw [fixed] at cell
  exact cell

private theorem relabel_bounds (names : Renaming) (fixed : names.regions = Equiv.refl RegionName) :
    sourceBounds names limits = limits := by
  funext r
  change limits (names.regions r) = limits r
  rw [fixed] <;> rfl

attribute [local irreducible] TrigonometricPrecision.evaluate in
theorem precision (rest : Algebra Word) (input output : RegionName) (narrow : Bool) (s : State Word)
    (words : Nat → FP.Value .fp32) (data : MemoryAs s input 64 (fun i => fp (words i)))
    (finite : narrow = Bool.false → ∀ i < 64, (words i).toRat?.isSome = Bool.true)
    (read : 8192 ≤ limits input) (write : 8192 ≤ limits output)
    (target : List ComputeStmt) (names : Renaming) (fixed : names.regions = Equiv.refl RegionName)
    (exactSource : ProgramCorrespondence names (TrigonometricPrecision.code 8192 input output narrow).surfaceBody target) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits target s t ∧
      MemoryAs t output 64 (fun i => if narrow then bf (FP.cast .bf16 .ieeeValue (words i)) else fp (words i)) ∧
      PreservesOtherRegions output s t := by
  let m := TrigonometricProfile.primitive rest
  let a := relabel names.symm s
  let u := (TrigonometricPrecision.evaluate m 8192 input output narrow a).val
  have fixedInverse : names.symm.regions = Equiv.refl RegionName := by
    change names.regions.symm = Equiv.refl RegionName
    rw [fixed] <;> rfl
  have before := relabel_memory names.symm fixedInverse s
  have after := relabel_memory names fixed u
  have inA : MemoryAs a input 64 (fun i => fp (words i)) := by
    intro i hi
    exact (before input i).trans (data i hi)
  have verified := TrigonometricPrecision.safe m 8192 input output narrow a limits read write
  have safe : Safety.traceSafeList (TrigonometricProfile.backend rest) (sourceBounds names limits)
      (TrigonometricPrecision.code 8192 input output narrow).surfaceBody a :=
    (relabel_bounds names fixed).symm ▸ verified
  obtain ⟨ran, checked⟩ := exactSource.transfer (TrigonometricProfile.backend rest) limits s u
    (TrigonometricPrecision.evaluate m 8192 input output narrow a).property safe
  have wordsU : MemoryAs u output 64 (fun i => if narrow then bf (FP.cast .bf16 .ieeeValue (words i)) else fp (words i)) := by
    cases narrow
    · exact TrigonometricPrecision.scaled rest 8192 input output a (by decide) words inA (finite rfl)
    · exact TrigonometricPrecision.narrowed rest 8192 input output a (by decide) words inA
  refine ⟨relabel names u, ⟨ran, checked⟩, ?_, ?_⟩
  · intro i hi
    exact (after output i).trans (wordsU i hi)
  · intro r i outside
    exact (after r i).trans ((TrigonometricPrecision.frame m 8192 input output narrow a r i outside).trans (before r i))

#axiomsClean word_finite
#axiomsClean trig_frame
#axiomsClean preserve
#axiomsClean trig
#axiomsClean relabel_memory
#axiomsClean relabel_bounds
#axiomsClean precision

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricRun

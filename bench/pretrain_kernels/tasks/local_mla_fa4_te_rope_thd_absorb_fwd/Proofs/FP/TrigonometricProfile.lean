import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus64 minus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd

noncomputable section

def withSincos (rest : Algebra Word) : Algebra Word :=
  { rest with unary := fun p op value =>
      match op with
      | .sin => store32 (TrigonometricWords.evaluate Real.sin value.f32)
      | .cos => store32 (TrigonometricWords.evaluate Real.cos value.f32)
      | _ => rest.unary p op value }

abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile (withSincos rest))
abbrev backend (rest : Algebra Word) := model (primitive rest)

def sine (angle : FP.Value .fp32) : FP.Value .fp32 :=
  if angle = zero32 then zero32 else TrigonometricWords.evaluate Real.sin angle

def cosine (angle : FP.Value .fp32) : FP.Value .fp32 :=
  if angle = zero32 then one32 else TrigonometricWords.evaluate Real.cos angle

theorem sine_read (rest : Algebra Word) (p : Option ComputeDType) (angle : FP.Value .fp32) :
    (backend rest).unary p .sin (store32 angle) = store32 (sine angle) := by
  change (if angle = zero32 then store32 zero32 else store32 (TrigonometricWords.evaluate Real.sin angle)) = _
  unfold sine
  split <;> simp_all

theorem cosine_read (rest : Algebra Word) (p : Option ComputeDType) (angle : FP.Value .fp32) :
    (backend rest).unary p .cos (store32 angle) = store32 (cosine angle) := by
  change (if angle = zero32 then store32 one32 else store32 (TrigonometricWords.evaluate Real.cos angle)) = _
  unfold cosine
  split <;> simp_all

theorem exact_narrow (rest : Algebra Word) (p : Option ComputeDType) (x : FP.Value .fp32) :
    (backend rest).cast p .real .bf16 (store32 x) = store16 (FP.cast .bf16 .ieeeValue x) := by
  change (if (0 : BitVec 64) = minus64 then store16 minus16 else store16 (FP.cast .bf16 .ieeeValue x)) = _
  rw [if_neg (by decide +kernel)]

theorem sine_word_finite {angle : FP.Value .fp32} {q : Rat} (input : angle.toRat? = some q) :
    (sine angle).toRat?.isSome = Bool.true := by
  unfold sine
  split
  · decide +kernel
  · exact TrigonometricWords.finite_word Real.sin input

theorem cosine_word_finite {angle : FP.Value .fp32} {q : Rat} (input : angle.toRat? = some q) :
    (cosine angle).toRat?.isSome = Bool.true := by
  unfold cosine
  split
  · decide +kernel
  · exact TrigonometricWords.finite_word Real.cos input

theorem sine_finite {angle : FP.Value .fp32} {q : Rat} (input : angle.toRat? = some q) :
    ∃ sign magnitude, (FP.cast .bf16 .ieeeValue (sine angle)).decode = .finite sign magnitude := by
  unfold sine
  split
  · exact ⟨Bool.false, 0, by decide +kernel⟩
  · exact (TrigonometricWords.finite_sincos Real.sin input).2

theorem cosine_finite {angle : FP.Value .fp32} {q : Rat} (input : angle.toRat? = some q) :
    ∃ sign magnitude, (FP.cast .bf16 .ieeeValue (cosine angle)).decode = .finite sign magnitude := by
  unfold cosine
  split
  · exact ⟨Bool.false, 1, by decide +kernel⟩
  · exact (TrigonometricWords.finite_sincos Real.cos input).2

#axiomsClean sine_read
#axiomsClean cosine_read
#axiomsClean exact_narrow
#axiomsClean sine_word_finite
#axiomsClean cosine_word_finite
#axiomsClean sine_finite
#axiomsClean cosine_finite

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile

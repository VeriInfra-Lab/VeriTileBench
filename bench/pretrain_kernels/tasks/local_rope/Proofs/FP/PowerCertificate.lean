import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.FrequencyValues
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhasePair
namespace VeriTile.Triton.FP.RopeLayout.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 9000000

/-- Correctly rounded binary32 words for the source's 64 powers of 10000.
The certificate below checks both adjacent rounding midpoints using integers. -/
def powerWords : Vector Nat 64 := #v[
  0x3f800000, 0x3f93cfe5, 0x3faab0d5, 0x3fc51c50, 0x3fe39ea9, 0x40036cf4, 0x4017c496, 0x402f4244,
  0x404a62c2, 0x4069b621, 0x4086f161, 0x409bd461, 0x40b3f300, 0x40cfcd58, 0x40eff755, 0x410a8de6,
  0x41200000, 0x4138c3df, 0x41555d0a, 0x41766364, 0x418e432a, 0x41a44831, 0x41bdb5bc, 0x41db12d6,
  0x41fcfb72, 0x421211d5, 0x4228adb9, 0x4242c979, 0x4260efc0, 0x4281e057, 0x4295fa95, 0x42ad3160,
  0x42c80000, 0x42e6f4d6, 0x43055a26, 0x4319fe1e, 0x4331d3f4, 0x434d5a3e, 0x436d232b, 0x4388ebc5,
  0x439e1d27, 0x43b6964a, 0x43d2d927, 0x43f37bd8, 0x440c95d8, 0x4422586d, 0x443b793b, 0x44587db7,
  0x447a0000, 0x44905906, 0x44a6b0b0, 0x44c07da6, 0x44de48f1, 0x45005867, 0x451435fb, 0x452b26b7,
  0x4545a471, 0x45643bdc, 0x4583c7b8, 0x45982d67, 0x45afbb4e, 0x45caee88, 0x45ea5789, 0x46074e93
]

private def scaledByTwo24 (raw : Nat) : Nat :=
  (raw % 8388608 + 8388608)*2^(raw/8388608 - 126)

private def central (i : Fin 64) : Nat := 10000^i.val * 2^1600

/-- For each exponent i/64, the exact positive root lies strictly between the
candidate word's two binary32 rounding midpoints, so a tie cannot occur. -/
theorem power_midpoint_certificate (i : Fin 64) :
    let raw := powerWords[i.val]
    (scaledByTwo24 (raw - 1) + scaledByTwo24 raw)^64 < central i ∧
    central i < (scaledByTwo24 raw + scaledByTwo24 (raw + 1))^64 := by
  revert i
  decide +kernel

def exponentWord (i : Fin 64) : Word := store32
  (FP.div .ieeeValue (castPosition (i.val*2)).f32 (castPosition 128).f32)

theorem exponentWord_decode (i : Fin 64) :
    (exponentWord i).f32.decode = .finite Bool.false ((i.val : Rat)/64) := by
  revert i
  decide +kernel

def trueFrequency (power : Word) : Word := store32 (FP.mul .ieeeValue
  (FP.div .ieeeValue (castPosition 1).f32 power.f32) (castPosition 1).f32)

def positiveFinite (w : Word) : Prop :=
  match w.f32.decode with
  | .finite neg q => neg = Bool.false ∧ 0≤q
  | _ => False

instance (w : Word) : Decidable (positiveFinite w) := by
  unfold positiveFinite
  split <;> infer_instance

theorem positiveFinite_elim (w : Word) (h : positiveFinite w) :
    ∃ q : Rat, 0 ≤ q ∧ w.f32.decode = .finite Bool.false q := by
  unfold positiveFinite at h
  split at h <;> rename_i matched <;> try contradiction
  obtain ⟨eq,nonneg⟩ := h
  exact ⟨_,nonneg,by simpa only [eq] using matched⟩

def powerRest (rest : Algebra Word) : Algebra Word :=
  {rest with binary := fun p d op a b =>
    if op == .pow && a.f32 == (castPosition 10000).f32 then
      match (List.finRange 64).find? (fun i => (exponentWord i).f32 == b.f32) with
      | some i => store32 (FP.Value.ofBits .fp32 (powerWords[i.val]))
      | none => rest.binary p d op a b
    else rest.binary p d op a b}

theorem powerRest_on_exponents (rest : Algebra Word) (i : Fin 64) :
    (powerRest rest).binary (some .fp32) .real .pow (castPosition 10000) (exponentWord i) =
      store32 (FP.Value.ofBits .fp32 (powerWords[i.val])) := by
  have found (j : Fin 64) :
      (List.finRange 64).find? (fun k => (exponentWord k).f32 == (exponentWord j).f32) = some j := by
    revert j
    decide +kernel
  have reflexive : ((castPosition 10000).f32 == (castPosition 10000).f32) = Bool.true := by decide +kernel
  simp [powerRest,found,reflexive]

theorem table_frequency_positive (i : Fin 64) :
    positiveFinite (trueFrequency (store32 (FP.Value.ofBits .fp32 (powerWords[i.val])))) := by
  revert i
  decide +kernel

#axiomsClean power_midpoint_certificate
#axiomsClean exponentWord_decode
#axiomsClean positiveFinite_elim
#axiomsClean powerRest_on_exponents
#axiomsClean table_frequency_positive
end
end VeriTile.Triton.FP.RopeLayout.Forward

import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhasePair
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage8
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage10
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

theorem original5_exact : original5=Forward.original5 := rfl
theorem original6_exact : original6=Forward.original6 := rfl
theorem original7_exact : original7=Forward.original7 := rfl
theorem candidate5_exact : candidate5=Forward.candidate5 := rfl

def oldPhaseAddr (p : Fin 128) (h : Fin 64) (high : Bool) : Nat :=
  p.val*128+h.val+(if high then 64 else 0)

def newPhaseAddr (p : Fin 128) (h : Fin 64) (odd : Bool) : Nat :=
  p.val*128+2*h.val+(if odd then 1 else 0)

theorem oldPhase_bound (p : Fin 128) (h : Fin 64) (high : Bool) :
    oldPhaseAddr p h high<16384 := by
  have := p.isLt
  have := h.isLt
  cases high <;> simp [oldPhaseAddr] <;> omega

theorem newPhase_bound (p : Fin 128) (h : Fin 64) (odd : Bool) :
    newPhaseAddr p h odd<16384 := by
  have := p.isLt
  have := h.isLt
  cases odd <;> simp [newPhaseAddr] <;> omega

theorem oldPhase_row (p : Fin 128) (h : Fin 64) (high : Bool) :
    oldPhaseAddr p h high/128%128=p.val ∧ oldPhaseAddr p h high%64=h.val := by
  have := p.isLt
  have := h.isLt
  cases high <;> simp [oldPhaseAddr] <;> omega

theorem newPhase_row (p : Fin 128) (h : Fin 64) (odd : Bool) :
    newPhaseAddr p h odd/128%128=p.val ∧ newPhaseAddr p h odd%128/2%64=h.val := by
  have := p.isLt
  have := h.isLt
  cases odd <;> simp [newPhaseAddr] <;> omega

def FlatPhaseAgree (r q : RegionName) (s t : State Word) : Prop :=
  ∀ (p : Fin 128) (h : Fin 64) (high odd : Bool),
    s.mem r (oldPhaseAddr p h high) = t.mem q (newPhaseAddr p h odd)

def AllProductsAgree (s t : State Word) : Prop :=
  ∀ (p : Fin 128) (h : Fin 64) (high : Bool),
    (s.mem "vcat_1" (oldPhaseAddr p h high)).read .real =
    (t.mem "candidate_vmul_1" (p.val*64+h.val)).read .real

def originalProductCode :=
  original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody

structure ProductExecution (rest : Algebra Word) (b : RegionName → Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b originalProductCode s x
  candidateTrace : Trace (model rest) b candidate5.surfaceBody t y
  products : AllProductsAgree x y
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vto_copy_2" ∨ 128 ≤ i) → (r ≠ "vbmm" ∨ 8192 ≤ i) →
    (r ≠ "vcat_1" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmul_1" ∨ 8192 ≤ i) → y.mem r i = t.mem r i

open Forward (runOriginal5 dotWork runOriginal7 runCandidate5 widthOriginal5_exact dotWidth_exact
  widthOriginal7_exact widthCandidate5_exact safeOriginal5 dotWorkTrace safeOriginal7 safeCandidate5
  frameOriginal5 position_word_at dot_word_at candidate_phase_at concatOriginal_at
  frameOriginal7 dot_frame frameCandidate5)

attribute [local irreducible] runOriginal5 runOriginal7 dotWork runCandidate5 in
theorem paired_products (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (originalFrequency : 64 ≤ b "vmul") (positions : 128 ≤ b "vto_copy_2")
    (referenceProducts : 8192 ≤ b "vbmm") (candidateFrequency : 64 ≤ b "candidate_vmul")
    (candidateProducts : 8192 ≤ b "candidate_vmul_1")
    (refAngles : 16384 ≤ b "vcat_1") (sameFreq : Forward.frequencyCompatible s t) :
    ∃ x y, ProductExecution rest b s t x y := by
  let a := runOriginal5 rest 128 s
  let d := dotWork rest 64 128 a.val
  let x := runOriginal7 rest 16384 d.val
  let c := runCandidate5 rest 8192 t
  have ta : Trace (model rest) b original5.surfaceBody s a.val := by
    rw [original5_exact,← widthOriginal5_exact]
    exact ⟨a.property, safeOriginal5 rest _ s b positions⟩
  have td : Trace (model rest) b original6.surfaceBody a.val d.val := by
    rw [original6_exact,← dotWidth_exact]
    exact dotWorkTrace rest 64 128 a.val b (by decide) (by decide) originalFrequency positions referenceProducts
  have tx : Trace (model rest) b original7.surfaceBody d.val x.val := by
    rw [original7_exact,← widthOriginal7_exact]
    exact ⟨x.property, safeOriginal7 rest _ d.val b referenceProducts (by decide) refAngles⟩
  have tc : Trace (model rest) b candidate5.surfaceBody t c.val := by
    rw [candidate5_exact,← widthCandidate5_exact]
    exact ⟨c.property, safeCandidate5 rest _ t b candidateFrequency (by decide) candidateProducts⟩
  refine ⟨x.val,c.val,ta.concat (td.concat tx),tc,?_,?_,?_⟩
  · intro p f high
    let j : Fin 16384 := ⟨oldPhaseAddr p f high,oldPhase_bound p f high⟩
    let k : Fin 8192 := ⟨p.val*64+f.val,by have := p.isLt; have := f.isLt; omega⟩
    have indexFreq : k.val%64=f.val := by dsimp [k]; omega
    have indexPos : k.val/64%128=p.val := by dsimp [k]; omega
    have fmod : f.val%64=f.val := Nat.mod_eq_of_lt f.isLt
    have pmod : p.val%128=p.val := Nat.mod_eq_of_lt p.isLt
    have freq : a.val.mem "vmul" f.val = s.mem "vmul" f.val :=
      frameOriginal5 rest 128 s "vmul" f.val (Or.inl (by decide))
    obtain ⟨paired,q,qNonnegative,qDecoded⟩ := sameFreq f
    have position := position_word_at rest 128 s p
    have dotAt := dot_word_at rest 64 128 a.val (by decide) f p
    have prodAt := candidate_phase_at rest 8192 t k
    rw [fmod, pmod, freq, position] at dotAt
    rw [indexFreq, indexPos, ← paired] at prodAt
    change (x.val.mem "vcat_1" j.val).read .real = _
    rw [concatOriginal_at]
    change (d.val.mem "vbmm" (j.val%64*128+(j.val/128%128))).read .real = _
    rw [(oldPhase_row p f high).1,(oldPhase_row p f high).2,dotAt,prodAt]
    change store32 (FP.add .ieeeValue (FP.Value.zero .fp32)
      (FP.mul .ieeeValue ((s.mem "vmul" f.val).read .real).f32 (castPosition p.val).f32)) =
      store32 (FP.mul .ieeeValue (castPosition p.val).f32
        ((s.mem "vmul" f.val).read .real).f32)
    rw [single_positive_product _ _ q (p.val : Rat) qNonnegative (by positivity) qDecoded (position_decode p)]
  · intro r i ha hd hx
    change (runOriginal7 rest 16384 d.val).val.mem r i = _
    rw [frameOriginal7 _ _ _ r i hx]
    rw [dot_frame _ _ _ _ (by decide) (by decide) r i hd]
    exact frameOriginal5 _ _ _ r i ha
  · exact frameCandidate5 rest _ t

#axiomsClean paired_products
end
end VeriTile.Triton.FP.RopeLayout.Interleave

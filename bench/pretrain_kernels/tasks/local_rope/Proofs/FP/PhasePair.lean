import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseDotMemory
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseConcat
namespace VeriTile.Triton.FP.RopeLayout.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def originalPhaseCode :=
  original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody

def candidatePhaseCode :=
  candidate5.surfaceBody ++ candidate6.surfaceBody

def frequencyCompatible (s t : State Word) : Prop :=
  ∀ i : Fin 64,
    s.mem "vmul" i.val = t.mem "candidate_vmul" i.val ∧
    ∃ a : Rat, 0 ≤ a ∧ ((s.mem "vmul" i.val).read .real).f32.decode = .finite Bool.false a

structure PhaseOutput (rest : Algebra Word) (b : RegionName → Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b originalPhaseCode s x
  candidateTrace : Trace (model rest) b candidatePhaseCode t y
  angle : ∀ j : Fin 16384, x.mem "vcat_1" j.val = y.mem "candidate_vcat" j.val
  originalFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vto_copy_2" ∨ 128 ≤ i) → (r ≠ "vbmm" ∨ 8192 ≤ i) →
    (r ≠ "vcat_1" ∨ 16384 ≤ i) → x.mem r i = s.mem r i
  candidateFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vmul_1" ∨ 8192 ≤ i) →
    (r ≠ "candidate_vcat" ∨ 16384 ≤ i) → y.mem r i = t.mem r i

attribute [local irreducible] runOriginal5 runOriginal7 dotWork runCandidate5 runCandidate6 in
theorem paired_angles (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (originalFrequency : 64 ≤ b "vmul") (positions : 128 ≤ b "vto_copy_2")
    (referenceProducts : 8192 ≤ b "vbmm") (candidateFrequency : 64 ≤ b "candidate_vmul")
    (candidateProducts : 8192 ≤ b "candidate_vmul_1")
    (refAngles : 16384 ≤ b "vcat_1") (newAngles : 16384 ≤ b "candidate_vcat")
    (sameFreq : frequencyCompatible s t) : ∃ x y, PhaseOutput rest b s t x y := by
  let a := runOriginal5 rest 128 s
  let d := dotWork rest 64 128 a.val
  let x := runOriginal7 rest 16384 d.val
  let c := runCandidate5 rest 8192 t
  let y := runCandidate6 rest 16384 c.val
  have ta : Trace (model rest) b original5.surfaceBody s a.val := by
    rw [← widthOriginal5_exact]
    exact ⟨a.property, safeOriginal5 rest _ s b positions⟩
  have td : Trace (model rest) b original6.surfaceBody a.val d.val := by
    rw [← dotWidth_exact]
    exact dotWorkTrace rest 64 128 a.val b (by decide) (by decide) originalFrequency positions referenceProducts
  have tx : Trace (model rest) b original7.surfaceBody d.val x.val := by
    rw [← widthOriginal7_exact]
    exact ⟨x.property, safeOriginal7 rest _ d.val b referenceProducts (by decide) refAngles⟩
  have tc : Trace (model rest) b candidate5.surfaceBody t c.val := by
    rw [← widthCandidate5_exact]
    exact ⟨c.property, safeCandidate5 rest _ t b candidateFrequency (by decide) candidateProducts⟩
  have ty : Trace (model rest) b candidate6.surfaceBody c.val y.val := by
    rw [← widthCandidate6_exact]
    exact ⟨y.property, safeCandidate6 rest _ c.val b candidateProducts (by decide) newAngles⟩
  refine ⟨x.val,y.val, ta.concat (td.concat tx),tc.concat ty,?_,?_,?_⟩
  · intro j
    let f : Fin 64 := ⟨j.val%64,Nat.mod_lt _ (by decide)⟩
    let p : Fin 128 := ⟨j.val/128%128,Nat.mod_lt _ (by decide)⟩
    let k : Fin 8192 := ⟨p.val*64+f.val,by have := p.isLt; have := f.isLt; omega⟩
    have indexFreq : k.val%64=f.val := by dsimp [k]; omega
    have indexPos : k.val/64%128=p.val := by dsimp [k]; omega
    have fmod : f.val%64=f.val := Nat.mod_eq_of_lt f.isLt
    have pmod : p.val%128=p.val := Nat.mod_eq_of_lt p.isLt
    have freq : a.val.mem "vmul" f.val = s.mem "vmul" f.val :=
      frameOriginal5 rest 128 s "vmul" f.val (Or.inl (by decide))
    obtain ⟨paired, q, qNonnegative, qDecoded⟩ := sameFreq f
    have position : a.val.mem "vto_copy_2" p.val = Cell.mk .real (castPosition p.val) :=
      position_word_at rest 128 s p
    have dotAt := dot_word_at rest 64 128 a.val (by decide) f p
    have prodAt := candidate_phase_at rest 8192 t k
    rw [fmod, pmod, freq, position] at dotAt
    rw [indexFreq, indexPos, ← paired] at prodAt
    rw [concatOriginal_at,concatCandidate_at]
    change Cell.mk .real ((d.val.mem "vbmm" (f.val*128+p.val)).read .real) =
      Cell.mk .real ((c.val.mem "candidate_vmul_1" k.val).read .real)
    rw [dotAt,prodAt]
    change Cell.mk .real (store32 (FP.add .ieeeValue (FP.Value.zero .fp32)
      (FP.mul .ieeeValue ((s.mem "vmul" f.val).read .real).f32 (castPosition p.val).f32))) =
      Cell.mk .real (store32 (FP.mul .ieeeValue (castPosition p.val).f32
        ((s.mem "vmul" f.val).read .real).f32))
    rw [single_positive_product _ _ q (p.val : Rat) qNonnegative (by positivity) qDecoded (position_decode p)]
  · intro r i ha hd hx
    change (runOriginal7 rest 16384 d.val).val.mem r i = _
    rw [frameOriginal7 _ _ _ r i hx]
    rw [dot_frame _ _ _ _ (by decide) (by decide) r i hd]
    exact frameOriginal5 _ _ _ r i ha
  · intro r i hc hy
    change (runCandidate6 rest 16384 c.val).val.mem r i = _
    rw [frameCandidate6 _ _ _ r i hy]
    exact frameCandidate5 _ _ _ r i hc

#axiomsClean paired_angles
end
end VeriTile.Triton.FP.RopeLayout.Forward

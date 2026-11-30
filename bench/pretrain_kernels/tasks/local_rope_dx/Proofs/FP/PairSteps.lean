import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.TailExecution
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail14
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail15
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail19
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.RopeLayout.Forward (TailNeeds TailStep)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 13000000

def gradNeeds14 : TailNeeds := [("input0",524288), ("vto_copy_4",16384), ("candidate_vto_copy_3",16384), ("vmul_9",524288), ("candidate_vmul_7",524288)]

attribute [local irreducible] runOriginal14 runCandidate13 in
theorem grad_step14At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : gradNeeds14.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (sin : (∀ x, x<16384 → s.mem "vto_copy_4" x=t.mem "candidate_vto_copy_3" x))
    : ∃ x y, TailStep rest b ⟨"vmul_9","candidate_vmul_7",524288⟩
        (widthOriginal14 rowsA).surfaceBody (widthCandidate13 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_9" (inputLayout a)=y.mem "candidate_vmul_7" (positionLayout a) := by
  let x := runOriginal14 rest rowsA s
  let y := runCandidate13 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal14 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal14 rest _ s b
      (bounds ("input0",524288) (by simp [gradNeeds14])) (bounds ("vto_copy_4",16384) (by simp [gradNeeds14])) fitsA (fitsA.trans (bounds ("vmul_9",524288) (by simp [gradNeeds14])))⟩
  have newTrace : Trace (model rest) b (widthCandidate13 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate13 rest _ t b
      (bounds ("input0",524288) (by simp [gradNeeds14])) (bounds ("candidate_vto_copy_3",16384) (by simp [gradNeeds14])) fitsB (fitsB.trans (bounds ("candidate_vmul_7",524288) (by simp [gradNeeds14])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal14 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate13 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedGradient14 rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (positionLayout_bound a) coverB) sameInput sin

theorem grad_step14 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : gradNeeds14.Fits b)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (sin : (∀ x, x<16384 → s.mem "vto_copy_4" x=t.mem "candidate_vto_copy_3" x))
    : ∃ x y, TailStep rest b ⟨"vmul_9","candidate_vmul_7",524288⟩
        original14.surfaceBody candidate13.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_9" (inputLayout a)=y.mem "candidate_vmul_7" (positionLayout a) := by
  simpa only [widthOriginal14_exact,widthCandidate13_exact] using
    grad_step14At rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) sameInput sin

#axiomsClean grad_step14

def gradNeeds15 : TailNeeds := [("vmul_9",524288), ("candidate_vmul_7",524288), ("vneg_2",262144), ("candidate_vneg_1",262144)]

attribute [local irreducible] runOriginal15 runCandidate14 in
theorem grad_step15At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : gradNeeds15.Fits b)
    (fitsA : rowsA ≤ 262144) (fitsB : rowsB ≤ 262144)
    (coverA : 262144 ≤ rowsA) (coverB : 262144 ≤ rowsB)
    (sameInput : (∀ x : Coordinate, s.mem "vmul_9" (inputLayout x)=t.mem "candidate_vmul_7" (positionLayout x)))
    : ∃ x y, TailStep rest b ⟨"vneg_2","candidate_vneg_1",262144⟩
        (widthOriginal15 rowsA).surfaceBody (widthCandidate14 rowsB).surfaceBody s t x y ∧
      ∀ a : HalfCoordinate, x.mem "vneg_2" (inputHalf a)=y.mem "candidate_vneg_1" (positionHalf a) := by
  let x := runOriginal15 rest rowsA s
  let y := runCandidate14 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal15 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal15 rest _ s b
      (bounds ("vmul_9",524288) (by simp [gradNeeds15])) fitsA (fitsA.trans (bounds ("vneg_2",262144) (by simp [gradNeeds15])))⟩
  have newTrace : Trace (model rest) b (widthCandidate14 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate14 rest _ t b
      (bounds ("candidate_vmul_7",524288) (by simp [gradNeeds15])) fitsB (fitsB.trans (bounds ("candidate_vneg_1",262144) (by simp [gradNeeds15])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal15 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate14 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedGradient15 rest rowsA rowsB s t a (lt_of_lt_of_le (inputHalf_bound a) coverA) (lt_of_lt_of_le (positionHalf_bound a) coverB) sameInput

theorem grad_step15 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : gradNeeds15.Fits b)
    (sameInput : (∀ x : Coordinate, s.mem "vmul_9" (inputLayout x)=t.mem "candidate_vmul_7" (positionLayout x)))
    : ∃ x y, TailStep rest b ⟨"vneg_2","candidate_vneg_1",262144⟩
        original15.surfaceBody candidate14.surfaceBody s t x y ∧
      ∀ a : HalfCoordinate, x.mem "vneg_2" (inputHalf a)=y.mem "candidate_vneg_1" (positionHalf a) := by
  simpa only [widthOriginal15_exact,widthCandidate14_exact] using
    grad_step15At rest 262144 262144 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) sameInput

#axiomsClean grad_step15

def gradNeeds19 : TailNeeds := [("input0",524288), ("vto_copy_3",16384), ("candidate_vto_copy_2",16384), ("vmul_10",524288), ("candidate_vmul_8",524288)]

attribute [local irreducible] runOriginal19 runCandidate16 in
theorem grad_step19At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : gradNeeds19.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (cos : (∀ x, x<16384 → s.mem "vto_copy_3" x=t.mem "candidate_vto_copy_2" x))
    : ∃ x y, TailStep rest b ⟨"vmul_10","candidate_vmul_8",524288⟩
        (widthOriginal19 rowsA).surfaceBody (widthCandidate16 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_10" (inputLayout a)=y.mem "candidate_vmul_8" (positionLayout a) := by
  let x := runOriginal19 rest rowsA s
  let y := runCandidate16 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal19 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal19 rest _ s b
      (bounds ("input0",524288) (by simp [gradNeeds19])) (bounds ("vto_copy_3",16384) (by simp [gradNeeds19])) fitsA (fitsA.trans (bounds ("vmul_10",524288) (by simp [gradNeeds19])))⟩
  have newTrace : Trace (model rest) b (widthCandidate16 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate16 rest _ t b
      (bounds ("input0",524288) (by simp [gradNeeds19])) (bounds ("candidate_vto_copy_2",16384) (by simp [gradNeeds19])) fitsB (fitsB.trans (bounds ("candidate_vmul_8",524288) (by simp [gradNeeds19])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal19 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate16 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedGradient19 rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (positionLayout_bound a) coverB) sameInput cos

theorem grad_step19 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : gradNeeds19.Fits b)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (cos : (∀ x, x<16384 → s.mem "vto_copy_3" x=t.mem "candidate_vto_copy_2" x))
    : ∃ x y, TailStep rest b ⟨"vmul_10","candidate_vmul_8",524288⟩
        original19.surfaceBody candidate16.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_10" (inputLayout a)=y.mem "candidate_vmul_8" (positionLayout a) := by
  simpa only [widthOriginal19_exact,widthCandidate16_exact] using
    grad_step19At rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) sameInput cos

#axiomsClean grad_step19

end
end VeriTile.Triton.FP.RopeLayout.Gradient

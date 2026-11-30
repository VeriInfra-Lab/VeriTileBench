import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Tail14
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Tail15
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Tail16
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Tail17
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Tail18
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Tail19
namespace VeriTile.Triton.FP.RopeLayout.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 15000

abbrev TailNeeds := List (RegionName × Nat)

def TailNeeds.Fits (regions : TailNeeds) (bounds : RegionName → Nat) : Prop :=
  ∀ p : RegionName × Nat, p ∈ regions → p.2 ≤ bounds p.1

structure TailStep (rest : Algebra Word) (b : RegionName → Nat) (destination : RegionPair)
    (left right : List ComputeStmt) (s t x y : State Word) : Prop where
  originalTrace : Trace (model rest) b left s x
  candidateTrace : Trace (model rest) b right t y
  originalFrame : ∀ r i, destination.OutsideOriginal r i → x.mem r i=s.mem r i
  candidateFrame : ∀ r i, destination.OutsideCandidate r i → y.mem r i=t.mem r i

def tailNeeds14 : TailNeeds := [("input0",524288), ("vto_copy_3",16384), ("candidate_vto_copy_2",16384), ("vmul_5",524288), ("candidate_vmul_5",524288)]

def tailNeeds15 : TailNeeds := [("input0",524288), ("vneg",262144), ("candidate_vneg",262144)]

def tailNeeds16 : TailNeeds := [("vneg",262144), ("input0",524288), ("candidate_vneg",262144), ("vcat_2",524288), ("candidate_vcat_1",524288)]

def tailNeeds17 : TailNeeds := [("vcat_2",524288), ("vto_copy_4",16384), ("candidate_vcat_1",524288), ("candidate_vto_copy_3",16384), ("vmul_6",524288), ("candidate_vmul_6",524288)]

def tailNeeds18 : TailNeeds := [("vmul_5",524288), ("vmul_6",524288), ("candidate_vmul_5",524288), ("candidate_vmul_6",524288), ("vadd",524288), ("candidate_vadd",524288)]

def tailNeeds19 : TailNeeds := [("vadd",524288), ("candidate_vcat_2",524288), ("out",524288)]

def tailCopyNeeds : TailNeeds := [("candidate_vadd",524288),("input0",524288),("candidate_vcat_2",524288)]

attribute [local irreducible] runOriginal14 runCandidate13 in
theorem tail_step14At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds14.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (cos : (∀ x, x<16384 → s.mem "vto_copy_3" x=t.mem "candidate_vto_copy_2" x))
    : ∃ x y, TailStep rest b ⟨"vmul_5","candidate_vmul_5",524288⟩
        (widthOriginal14 rowsA).surfaceBody (widthCandidate13 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_5" (inputLayout a)=y.mem "candidate_vmul_5" (positionLayout a) := by
  let x := runOriginal14 rest rowsA s
  let y := runCandidate13 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal14 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal14 rest _ s b
      (bounds ("input0",524288) (by simp [tailNeeds14])) (bounds ("vto_copy_3",16384) (by simp [tailNeeds14])) fitsA (fitsA.trans (bounds ("vmul_5",524288) (by simp [tailNeeds14])))⟩
  have newTrace : Trace (model rest) b (widthCandidate13 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate13 rest _ t b
      (bounds ("input0",524288) (by simp [tailNeeds14])) (bounds ("candidate_vto_copy_2",16384) (by simp [tailNeeds14])) fitsB (fitsB.trans (bounds ("candidate_vmul_5",524288) (by simp [tailNeeds14])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal14 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate13 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedTail14 rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (positionLayout_bound a) coverB) sameInput cos

theorem tail_step14 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds14.Fits b)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (cos : (∀ x, x<16384 → s.mem "vto_copy_3" x=t.mem "candidate_vto_copy_2" x))
    : ∃ x y, TailStep rest b ⟨"vmul_5","candidate_vmul_5",524288⟩
        original14.surfaceBody candidate13.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_5" (inputLayout a)=y.mem "candidate_vmul_5" (positionLayout a) := by
  simpa only [widthOriginal14_exact,widthCandidate13_exact] using
    tail_step14At rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) sameInput cos

#axiomsClean tail_step14

attribute [local irreducible] runOriginal15 runCandidate14 in
theorem tail_step15At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds15.Fits b)
    (fitsA : rowsA ≤ 262144) (fitsB : rowsB ≤ 262144)
    (coverA : 262144 ≤ rowsA) (coverB : 262144 ≤ rowsB)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    : ∃ x y, TailStep rest b ⟨"vneg","candidate_vneg",262144⟩
        (widthOriginal15 rowsA).surfaceBody (widthCandidate14 rowsB).surfaceBody s t x y ∧
      ∀ a : HalfCoordinate, x.mem "vneg" (inputHalf a)=y.mem "candidate_vneg" (positionHalf a) := by
  let x := runOriginal15 rest rowsA s
  let y := runCandidate14 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal15 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal15 rest _ s b
      (bounds ("input0",524288) (by simp [tailNeeds15])) fitsA (fitsA.trans (bounds ("vneg",262144) (by simp [tailNeeds15])))⟩
  have newTrace : Trace (model rest) b (widthCandidate14 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate14 rest _ t b
      (bounds ("input0",524288) (by simp [tailNeeds15])) fitsB (fitsB.trans (bounds ("candidate_vneg",262144) (by simp [tailNeeds15])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal15 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate14 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedTail15 rest rowsA rowsB s t a (lt_of_lt_of_le (inputHalf_bound a) coverA) (lt_of_lt_of_le (positionHalf_bound a) coverB) sameInput

theorem tail_step15 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds15.Fits b)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    : ∃ x y, TailStep rest b ⟨"vneg","candidate_vneg",262144⟩
        original15.surfaceBody candidate14.surfaceBody s t x y ∧
      ∀ a : HalfCoordinate, x.mem "vneg" (inputHalf a)=y.mem "candidate_vneg" (positionHalf a) := by
  simpa only [widthOriginal15_exact,widthCandidate14_exact] using
    tail_step15At rest 262144 262144 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) sameInput

#axiomsClean tail_step15

attribute [local irreducible] runOriginal16 runCandidate15 in
theorem tail_step16At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds16.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (rotation : (∀ x : HalfCoordinate, s.mem "vneg" (inputHalf x)=t.mem "candidate_vneg" (positionHalf x)))
    : ∃ x y, TailStep rest b ⟨"vcat_2","candidate_vcat_1",524288⟩
        (widthOriginal16 rowsA).surfaceBody (widthCandidate15 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vcat_2" (inputLayout a)=y.mem "candidate_vcat_1" (positionLayout a) := by
  let x := runOriginal16 rest rowsA s
  let y := runCandidate15 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal16 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal16 rest _ s b
      (bounds ("vneg",262144) (by simp [tailNeeds16])) (bounds ("input0",524288) (by simp [tailNeeds16])) fitsA (fitsA.trans (bounds ("vcat_2",524288) (by simp [tailNeeds16])))⟩
  have newTrace : Trace (model rest) b (widthCandidate15 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate15 rest _ t b
      (bounds ("candidate_vneg",262144) (by simp [tailNeeds16])) (bounds ("input0",524288) (by simp [tailNeeds16])) fitsB (fitsB.trans (bounds ("candidate_vcat_1",524288) (by simp [tailNeeds16])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal16 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate15 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedTail16 rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (positionLayout_bound a) coverB) sameInput rotation

theorem tail_step16 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds16.Fits b)
    (sameInput : (∀ x, x<524288 → s.mem "input0" x=t.mem "input0" x))
    (rotation : (∀ x : HalfCoordinate, s.mem "vneg" (inputHalf x)=t.mem "candidate_vneg" (positionHalf x)))
    : ∃ x y, TailStep rest b ⟨"vcat_2","candidate_vcat_1",524288⟩
        original16.surfaceBody candidate15.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vcat_2" (inputLayout a)=y.mem "candidate_vcat_1" (positionLayout a) := by
  simpa only [widthOriginal16_exact,widthCandidate15_exact] using
    tail_step16At rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) sameInput rotation

#axiomsClean tail_step16

attribute [local irreducible] runOriginal17 runCandidate16 in
theorem tail_step17At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds17.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (combined : (∀ x : Coordinate, s.mem "vcat_2" (inputLayout x)=t.mem "candidate_vcat_1" (positionLayout x)))
    (sin : (∀ x, x<16384 → s.mem "vto_copy_4" x=t.mem "candidate_vto_copy_3" x))
    : ∃ x y, TailStep rest b ⟨"vmul_6","candidate_vmul_6",524288⟩
        (widthOriginal17 rowsA).surfaceBody (widthCandidate16 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_6" (inputLayout a)=y.mem "candidate_vmul_6" (positionLayout a) := by
  let x := runOriginal17 rest rowsA s
  let y := runCandidate16 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal17 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal17 rest _ s b
      (bounds ("vcat_2",524288) (by simp [tailNeeds17])) (bounds ("vto_copy_4",16384) (by simp [tailNeeds17])) fitsA (fitsA.trans (bounds ("vmul_6",524288) (by simp [tailNeeds17])))⟩
  have newTrace : Trace (model rest) b (widthCandidate16 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate16 rest _ t b
      (bounds ("candidate_vcat_1",524288) (by simp [tailNeeds17])) (bounds ("candidate_vto_copy_3",16384) (by simp [tailNeeds17])) fitsB (fitsB.trans (bounds ("candidate_vmul_6",524288) (by simp [tailNeeds17])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal17 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate16 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedTail17 rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (positionLayout_bound a) coverB) combined sin

theorem tail_step17 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds17.Fits b)
    (combined : (∀ x : Coordinate, s.mem "vcat_2" (inputLayout x)=t.mem "candidate_vcat_1" (positionLayout x)))
    (sin : (∀ x, x<16384 → s.mem "vto_copy_4" x=t.mem "candidate_vto_copy_3" x))
    : ∃ x y, TailStep rest b ⟨"vmul_6","candidate_vmul_6",524288⟩
        original17.surfaceBody candidate16.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vmul_6" (inputLayout a)=y.mem "candidate_vmul_6" (positionLayout a) := by
  simpa only [widthOriginal17_exact,widthCandidate16_exact] using
    tail_step17At rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) combined sin

#axiomsClean tail_step17

attribute [local irreducible] runOriginal18 runCandidate17 in
theorem tail_step18At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds18.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (product1 : (∀ x : Coordinate, s.mem "vmul_5" (inputLayout x)=t.mem "candidate_vmul_5" (positionLayout x)))
    (product2 : (∀ x : Coordinate, s.mem "vmul_6" (inputLayout x)=t.mem "candidate_vmul_6" (positionLayout x)))
    : ∃ x y, TailStep rest b ⟨"vadd","candidate_vadd",524288⟩
        (widthOriginal18 rowsA).surfaceBody (widthCandidate17 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vadd" (inputLayout a)=y.mem "candidate_vadd" (positionLayout a) := by
  let x := runOriginal18 rest rowsA s
  let y := runCandidate17 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal18 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal18 rest _ s b
      (bounds ("vmul_5",524288) (by simp [tailNeeds18])) (bounds ("vmul_6",524288) (by simp [tailNeeds18])) fitsA (fitsA.trans (bounds ("vadd",524288) (by simp [tailNeeds18])))⟩
  have newTrace : Trace (model rest) b (widthCandidate17 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate17 rest _ t b
      (bounds ("candidate_vmul_5",524288) (by simp [tailNeeds18])) (bounds ("candidate_vmul_6",524288) (by simp [tailNeeds18])) fitsB (fitsB.trans (bounds ("candidate_vadd",524288) (by simp [tailNeeds18])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal18 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate17 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedTail18 rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (positionLayout_bound a) coverB) product1 product2

theorem tail_step18 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds18.Fits b)
    (product1 : (∀ x : Coordinate, s.mem "vmul_5" (inputLayout x)=t.mem "candidate_vmul_5" (positionLayout x)))
    (product2 : (∀ x : Coordinate, s.mem "vmul_6" (inputLayout x)=t.mem "candidate_vmul_6" (positionLayout x)))
    : ∃ x y, TailStep rest b ⟨"vadd","candidate_vadd",524288⟩
        original18.surfaceBody candidate17.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "vadd" (inputLayout a)=y.mem "candidate_vadd" (positionLayout a) := by
  simpa only [widthOriginal18_exact,widthCandidate17_exact] using
    tail_step18At rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) product1 product2

#axiomsClean tail_step18

attribute [local irreducible] runOriginal19 runCandidate19 in
theorem tail_step19At (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds19.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (restored : (∀ x : Coordinate, (s.mem "vadd" (inputLayout x)).read .bf16=(t.mem "candidate_vcat_2" (positionLayout x)).read .bf16))
    : ∃ x y, TailStep rest b ⟨"out","out",524288⟩
        (widthOriginal19 rowsA).surfaceBody (widthCandidate19 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "out" (inputLayout a)=y.mem "out" (inputLayout a) := by
  let x := runOriginal19 rest rowsA s
  let y := runCandidate19 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal19 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal19 rest _ s b
      (bounds ("vadd",524288) (by simp [tailNeeds19])) fitsA (fitsA.trans (bounds ("out",524288) (by simp [tailNeeds19])))⟩
  have newTrace : Trace (model rest) b (widthCandidate19 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate19 rest _ t b
      (bounds ("candidate_vcat_2",524288) (by simp [tailNeeds19])) fitsB (fitsB.trans (bounds ("out",524288) (by simp [tailNeeds19])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal19 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate19 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedTail19 rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (inputLayout_bound a) coverB) (restored a)

theorem tail_step19 (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : tailNeeds19.Fits b)
    (restored : (∀ x : Coordinate, (s.mem "vadd" (inputLayout x)).read .bf16=(t.mem "candidate_vcat_2" (positionLayout x)).read .bf16))
    : ∃ x y, TailStep rest b ⟨"out","out",524288⟩
        original19.surfaceBody candidate19.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "out" (inputLayout a)=y.mem "out" (inputLayout a) := by
  simpa only [widthOriginal19_exact,widthCandidate19_exact] using
    tail_step19At rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) restored

#axiomsClean tail_step19

attribute [local irreducible] runCandidate18 in
theorem tail_copyAt (rest : Algebra Word) (rows : Nat) (b : RegionName → Nat) (t : State Word)
    (bounds : tailCopyNeeds.Fits b) (fit : rows ≤ 524288) (cover : 524288 ≤ rows) :
    ∃ y, Trace (model rest) b (widthCandidate18 rows).surfaceBody t y ∧
      (∀ a : Coordinate, (y.mem "candidate_vcat_2" (positionLayout a)).read .bf16 =
        (t.mem "candidate_vadd" (positionLayout a)).read .bf16) ∧
      ∀ (r : RegionName) (j : Nat), r ≠ "candidate_vcat_2" ∨ 524288 ≤ j → y.mem r j=t.mem r j := by
  let y := runCandidate18 rest rows t
  have tr : Trace (model rest) b (widthCandidate18 rows).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate18 rest _ t b
      (bounds ("candidate_vadd",524288) (by simp [tailCopyNeeds]))
      (bounds ("input0",524288) (by simp [tailCopyNeeds])) fit
      (fit.trans (bounds ("candidate_vcat_2",524288) (by simp [tailCopyNeeds])))⟩
  refine ⟨y.val,tr,?_,?_⟩
  swap
  · intro r j outside
    exact frameCandidate18 rest _ t r j (outside.imp id (fit.trans ·))
  intro a
  change ((runCandidate18 rest rows t).val.mem "candidate_vcat_2" (positionLayout a)).read .bf16 = _
  rw [candidate18_copy_at _ _ _ a (lt_of_lt_of_le (positionLayout_bound a) cover)]
  rfl

theorem tail_copy (rest : Algebra Word) (b : RegionName → Nat) (t : State Word)
    (bounds : tailCopyNeeds.Fits b) :
    ∃ y, Trace (model rest) b candidate18.surfaceBody t y ∧
      (∀ a : Coordinate, (y.mem "candidate_vcat_2" (positionLayout a)).read .bf16 =
        (t.mem "candidate_vadd" (positionLayout a)).read .bf16) ∧
      ∀ (r : RegionName) (j : Nat), r ≠ "candidate_vcat_2" ∨ 524288 ≤ j → y.mem r j=t.mem r j := by
  simpa only [widthCandidate18_exact] using
    tail_copyAt rest 524288 b t bounds (Nat.le_refl _) (Nat.le_refl _)

#axiomsClean tail_copy
end
end VeriTile.Triton.FP.RopeLayout.Forward

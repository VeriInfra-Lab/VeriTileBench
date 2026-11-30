import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.PairSteps
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Witnesses
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.RotationWords
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.RopeLayout.Forward (TailNeeds)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 17000000

structure RotationPads (rest : Algebra Word) (b : RegionName→Nat) (left right : List ComputeStmt)
    (s t x y : State Word) : Prop where
  referenceTrace : Trace (model rest) b left s x
  candidateTrace : Trace (model rest) b right t y
  relation : ∀ i : Coordinate, ((x.mem "vadd_2" (inputLayout i)).read .bf16).bf =
    bfAdd zero ((y.mem "candidate_vcat_3" (positionLayout i)).read .bf16).bf
  referenceFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "vslice_backward" ∨ 524288 ≤ i) →
    (r ≠ "vslice_backward_1" ∨ 524288 ≤ i) → (r ≠ "vadd_2" ∨ 524288 ≤ i) → x.mem r i=s.mem r i
  transformedFrame : ∀ (r : RegionName) (i : Nat), (r ≠ "candidate_vcat_3" ∨ 524288 ≤ i) →
    y.mem r i=t.mem r i

def rotateNeeds : TailNeeds :=
  [("vneg_2",262144),("vmul_9",524288),("vslice_backward",524288),("vslice_backward_1",524288),
   ("vadd_2",524288),("candidate_vneg_1",262144),("candidate_vmul_7",524288),("candidate_vcat_3",524288)]

private theorem merge_observed_words
    (h l result candidate : Cell Word) (high low rotated : Word)
    (hEq : h=Cell.mk .bf16 high) (lEq : l=Cell.mk .bf16 low)
    (outEq : result=Cell.mk .bf16 (store16 (bfAdd (h.read .bf16).bf (l.read .bf16).bf)))
    (candEq : candidate=Cell.mk .bf16 rotated)
    (sumEq : bfAdd high.bf low.bf=bfAdd zero rotated.bf) :
    (result.read .bf16).bf=bfAdd zero (candidate.read .bf16).bf := by
  subst h l result candidate
  exact sumEq

private theorem assemble_rotation_words (reference afterHigh afterLow result candidate final : State Word)
    (highCells : ∀ i : Coordinate, afterHigh.mem "vslice_backward" (inputLayout i) =
      Cell.mk .bf16 (referenceHigh reference (inputLayout i)))
    (lowCells : ∀ i : Coordinate, afterLow.mem "vslice_backward_1" (inputLayout i) =
      Cell.mk .bf16 (referenceLow afterHigh (inputLayout i)))
    (keptHigh : ∀ i : Coordinate, afterLow.mem "vslice_backward" (inputLayout i) =
      afterHigh.mem "vslice_backward" (inputLayout i))
    (added : ∀ i : Coordinate, result.mem "vadd_2" (inputLayout i) =
      Cell.mk .bf16 (store16 (bfAdd
        ((afterLow.mem "vslice_backward" (inputLayout i)).read .bf16).bf
        ((afterLow.mem "vslice_backward_1" (inputLayout i)).read .bf16).bf)))
    (picked : ∀ i : Coordinate, final.mem "candidate_vcat_3" (positionLayout i) =
      Cell.mk .bf16 (candidateRotation candidate (positionLayout i)))
    (prod : ∀ i : Coordinate, afterHigh.mem "vmul_9" (inputLayout i) =
      candidate.mem "candidate_vmul_7" (positionLayout i))
    (neg : ∀ i : HalfCoordinate, reference.mem "vneg_2" (inputHalf i) =
      candidate.mem "candidate_vneg_1" (positionHalf i)) :
    ∀ i : Coordinate, ((result.mem "vadd_2" (inputLayout i)).read .bf16).bf =
      bfAdd zero ((final.mem "candidate_vcat_3" (positionLayout i)).read .bf16).bf := by
  intro i
  exact merge_observed_words
    (afterLow.mem "vslice_backward" (inputLayout i))
    (afterLow.mem "vslice_backward_1" (inputLayout i))
    (result.mem "vadd_2" (inputLayout i))
    (final.mem "candidate_vcat_3" (positionLayout i))
    (referenceHigh reference (inputLayout i)) (referenceLow afterHigh (inputLayout i))
    (candidateRotation candidate (positionLayout i))
    ((keptHigh i).trans (highCells i)) (lowCells i) (added i) (picked i)
    (padding_of_rotated_word reference afterHigh candidate i prod neg)

theorem rotate_at (rest : Algebra Word) (b : RegionName→Nat) (rowsA rowsB : Nat)
    (fitsA : rowsA≤524288) (fitsB : rowsB≤524288) (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (s t : State Word) (bounded : rotateNeeds.Fits b)
    (products : ∀ j : Coordinate, s.mem "vmul_9" (inputLayout j)=t.mem "candidate_vmul_7" (positionLayout j))
    (negative : ∀ j : HalfCoordinate, s.mem "vneg_2" (inputHalf j)=t.mem "candidate_vneg_1" (positionHalf j)) :
    ∃ x y, RotationPads rest b ((widthOriginal16 rowsA).surfaceBody ++
      (widthOriginal17 rowsA).surfaceBody ++ (widthOriginal18 rowsA).surfaceBody)
      (widthCandidate15 rowsB).surfaceBody s t x y := by
  obtain ⟨high,ht⟩ := launchOriginal16 rest b rowsA fitsA s
    (bounded ("vneg_2",262144) (by simp [rotateNeeds]))
    (fitsA.trans (bounded ("vslice_backward",524288) (by simp [rotateNeeds])))
  obtain ⟨low,lt⟩ := launchOriginal17 rest b rowsA fitsA high
    (bounded ("vmul_9",524288) (by simp [rotateNeeds]))
    (fitsA.trans (bounded ("vslice_backward_1",524288) (by simp [rotateNeeds])))
  obtain ⟨merged,mt⟩ := launchOriginal18 rest b rowsA fitsA low
    (bounded ("vslice_backward",524288) (by simp [rotateNeeds]))
    (bounded ("vslice_backward_1",524288) (by simp [rotateNeeds]))
    (fitsA.trans (bounded ("vadd_2",524288) (by simp [rotateNeeds])))
  obtain ⟨picked,pt⟩ := launchCandidate15 rest b rowsB fitsB t
    (bounded ("candidate_vmul_7",524288) (by simp [rotateNeeds]))
    (bounded ("candidate_vneg_1",262144) (by simp [rotateNeeds]))
    (fitsB.trans (bounded ("candidate_vcat_3",524288) (by simp [rotateNeeds])))
  refine ⟨merged,picked,ht.trace.concat (lt.trace.concat mt.trace),pt.trace,?_,?_,?_⟩
  · let a (i : Coordinate) : Fin rowsA := ⟨inputLayout i,(inputLayout_bound i).trans_le coverA⟩
    let c (i : Coordinate) : Fin rowsB := ⟨positionLayout i,(positionLayout_bound i).trans_le coverB⟩
    exact assemble_rotation_words s high low merged t picked
      (fun i => ht.cells (a i)) (fun i => lt.cells (a i))
      (fun i => lt.frame "vslice_backward" (inputLayout i) (Or.inl (by decide)))
      (fun i => mt.cells (a i)) (fun i => pt.cells (c i))
      (fun i => (ht.frame "vmul_9" (inputLayout i) (Or.inl (by decide))).trans (products i)) negative

  · intro r i highBound lowBound mergedBound
    rw [mt.frame r i (mergedBound.imp id (fitsA.trans ·)),
      lt.frame r i (lowBound.imp id (fitsA.trans ·)),ht.frame r i (highBound.imp id (fitsA.trans ·))]
  · intro r i other
    exact pt.frame r i (other.imp id (fitsB.trans ·))

theorem rotate (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (bounded : rotateNeeds.Fits b)
    (products : ∀ j : Coordinate, s.mem "vmul_9" (inputLayout j)=t.mem "candidate_vmul_7" (positionLayout j))
    (negative : ∀ j : HalfCoordinate, s.mem "vneg_2" (inputHalf j)=t.mem "candidate_vneg_1" (positionHalf j)) :
    ∃ x y, RotationPads rest b (original16.surfaceBody ++ original17.surfaceBody ++ original18.surfaceBody)
      candidate15.surfaceBody s t x y := by
  simpa only [widthOriginal16_exact,widthOriginal17_exact,widthOriginal18_exact,widthCandidate15_exact] using
    rotate_at rest b 524288 524288 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      s t bounded products negative

#axiomsClean rotate
end
end VeriTile.Triton.FP.RopeLayout.Gradient

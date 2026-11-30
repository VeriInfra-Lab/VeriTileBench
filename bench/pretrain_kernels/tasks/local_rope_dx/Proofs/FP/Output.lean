import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail21
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.TailExecution
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.RopeLayout.Forward (TailNeeds TailStep)
noncomputable section
set_option maxHeartbeats 15000000

theorem balancedGradOutput (rest : Algebra Word) (rowsA rowsB : Nat) (s t : State Word) (i : Coordinate)
    (insideA : inputLayout i < rowsA) (insideB : inputLayout i < rowsB)
    (rotated : (s.mem "vadd_3" (inputLayout i)).read .bf16 =
      (t.mem "candidate_vadd_2" (positionLayout i)).read .bf16) :
    (runOriginal21 rest rowsA s).val.mem "out" (inputLayout i) =
      (runCandidate20 rest rowsB t).val.mem "out" (inputLayout i) := by
  simp only [runOriginal21,runCandidate20]
  rw [PointwiseScratch.dense_at rowsA "out" _ _ _ insideA,
      PointwiseScratch.dense_at rowsB "out" _ _ _ insideB]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  have left := congrArg inputLayout (input_coordinates i)
  have right := congrArg positionLayout (input_coordinates i)
  dsimp only [inputLayout,positionLayout,inputCoordinates] at left right rotated ⊢
  rw [left,right,rotated]

#axiomsClean balancedGradOutput

def outputNeeds : TailNeeds := [("vadd_3",524288), ("candidate_vadd_2",524288), ("out",524288)]

attribute [local irreducible] runOriginal21 runCandidate20 in
theorem grad_outputAt (rest : Algebra Word) (rowsA rowsB : Nat) (b : RegionName → Nat) (s t : State Word)
    (bounds : outputNeeds.Fits b)
    (fitsA : rowsA ≤ 524288) (fitsB : rowsB ≤ 524288)
    (coverA : 524288 ≤ rowsA) (coverB : 524288 ≤ rowsB)
    (restored : (∀ x : Coordinate, (s.mem "vadd_3" (inputLayout x)).read .bf16=(t.mem "candidate_vadd_2" (positionLayout x)).read .bf16))
    : ∃ x y, TailStep rest b ⟨"out","out",524288⟩
        (widthOriginal21 rowsA).surfaceBody (widthCandidate20 rowsB).surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "out" (inputLayout a)=y.mem "out" (inputLayout a) := by
  let x := runOriginal21 rest rowsA s
  let y := runCandidate20 rest rowsB t
  have refTrace : Trace (model rest) b (widthOriginal21 rowsA).surfaceBody s x.val := by
    exact ⟨x.property,safeOriginal21 rest _ s b
      (bounds ("vadd_3",524288) (by simp [outputNeeds])) fitsA (fitsA.trans (bounds ("out",524288) (by simp [outputNeeds])))⟩
  have newTrace : Trace (model rest) b (widthCandidate20 rowsB).surfaceBody t y.val := by
    exact ⟨y.property,safeCandidate20 rest _ t b
      (bounds ("candidate_vadd_2",524288) (by simp [outputNeeds])) fitsB (fitsB.trans (bounds ("out",524288) (by simp [outputNeeds])))⟩
  refine ⟨x.val,y.val,⟨refTrace,newTrace,?_,?_⟩,?_⟩
  · intro r i outside
    exact frameOriginal21 rest _ s r i (outside.imp id (fitsA.trans ·))
  · intro r i outside
    exact frameCandidate20 rest _ t r i (outside.imp id (fitsB.trans ·))
  · intro a
    exact balancedGradOutput rest rowsA rowsB s t a (lt_of_lt_of_le (inputLayout_bound a) coverA) (lt_of_lt_of_le (inputLayout_bound a) coverB) (restored a)

theorem grad_output (rest : Algebra Word) (b : RegionName → Nat) (s t : State Word)
    (bounds : outputNeeds.Fits b)
    (restored : (∀ x : Coordinate, (s.mem "vadd_3" (inputLayout x)).read .bf16=(t.mem "candidate_vadd_2" (positionLayout x)).read .bf16))
    : ∃ x y, TailStep rest b ⟨"out","out",524288⟩
        original21.surfaceBody candidate20.surfaceBody s t x y ∧
      ∀ a : Coordinate, x.mem "out" (inputLayout a)=y.mem "out" (inputLayout a) := by
  simpa only [widthOriginal21_exact,widthCandidate20_exact] using
    grad_outputAt rest 524288 524288 b s t bounds (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) restored

#axiomsClean grad_output

end
end VeriTile.Triton.FP.RopeLayout.Gradient

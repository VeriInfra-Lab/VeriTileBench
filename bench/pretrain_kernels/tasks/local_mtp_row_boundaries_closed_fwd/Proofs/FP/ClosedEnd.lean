import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.OutputBase
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ClosedCast
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.DenseOutput

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames Outside)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7250000

attribute [local irreducible] originalClosedOutputIntsRun originalClosedCast64Run originalClosedCastBF16Run originalClosedReturnRun

theorem originalClosed_indices {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "vsort_value" j.val).read .int=BoundaryPair a c j) (j : Fin 4) :
    ((originalClosedOutputIntsRun 4 M s).val.mem "vcat" j.val).read .int=boundaryWord a c j.val := by
  rw [originalClosedOutputInts_cell 4 M s j,Cell.read_same]
  by_cases first : j.val < 1
  · simp [first,boundaryWord]
  · by_cases marked : j.val < 3
    · have small : j.val-1<2 := by omega
      have mod : (j.val-1)%127=j.val-1 := Nat.mod_eq_of_lt (small.trans_le (by decide))
      have src : (s.mem "vsort_value" (j.val-1)).read .int=BoundaryPair a c ⟨j.val-1,small⟩ :=
        pair ⟨j.val-1,small⟩
      simp only [first,marked,if_false,if_true,mod,src]
      exact boundaryPair_word a c j.val first marked
    · have n1 : j.val≠1 := by omega
      have n2 : j.val≠2 := by omega
      simp [boundaryWord,first,n1,n2,marked]

def originalClosedEndCode :=
  originalClosedOutputInts.surfaceBody ++ originalClosedCast64.surfaceBody ++ originalClosedCastBF16.surfaceBody ++ originalClosedReturn.surfaceBody

def originalClosedEndWrites : List Window :=
  [("vcat",4), ("vto_copy",4), ("vto_copy_1",4), ("out",4)]

theorem originalClosed_end {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "vsort_value" j.val).read .int=BoundaryPair a c j)
    (b : RegionName→Nat) (bounds : FinalBounds 4 Bool.false b)
    (exactCast : SmallFP64Cast M) :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b originalClosedEndCode s t ∧ Frames originalClosedEndWrites s t ∧
      ∀ j : Fin 4, t.mem "out" j.val=CastWord M a c j.val := by
  let step0 := originalClosedOutputIntsRun 4 M s
  have trace0 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalClosedOutputInts.surfaceBody s step0.val :=
    ⟨step0.property,originalClosedOutputInts_safe 4 M s b bounds.oldInt bounds.sorted ⟩
  have frame0 : Frames [("vcat",4)] s step0.val :=
    one_write _ _ (originalClosedOutputInts_frame 4 M s)
  let step1 := originalClosedCast64Run 4 M step0.val
  have trace1 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalClosedCast64.surfaceBody step0.val step1.val :=
    ⟨step1.property,originalClosedCast64_safe 4 M step0.val b bounds.oldInt bounds.old64⟩
  have frame1 : Frames [("vto_copy",4)] step0.val step1.val :=
    one_write _ _ (originalClosedCast64_frame 4 M step0.val)
  let step2 := originalClosedCastBF16Run 4 M step1.val
  have trace2 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalClosedCastBF16.surfaceBody step1.val step2.val :=
    ⟨step2.property,originalClosedCastBF16_safe 4 M step1.val b bounds.old64 bounds.oldBF16⟩
  have frame2 : Frames [("vto_copy_1",4)] step1.val step2.val :=
    one_write _ _ (originalClosedCastBF16_frame 4 M step1.val)
  let step3 := originalClosedReturnRun 4 M step2.val
  have trace3 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalClosedReturn.surfaceBody step2.val step3.val :=
    ⟨step3.property,originalClosedReturn_safe 4 M step2.val b bounds.oldBF16 bounds.out⟩
  have frame3 : Frames [("out",4)] step2.val step3.val :=
    one_write _ _ (originalClosedReturn_frame 4 M step2.val)
  refine ⟨step3.val,trace0.concat (trace1.concat (trace2.concat (trace3))),frame0.append (frame1.append (frame2.append (frame3))),?_⟩
  intro j
  rw [originalClosedReturn_cell 4 M step2.val j,
    originalClosedCastBF16_cell 4 M step1.val j,
    Cell.read_same,
    originalClosedCast64_cell 4 M step0.val j,
    Cell.read_same,
    originalClosed_indices M s a c pair j]
  obtain ⟨lo,hi⟩ := boundaryWord_small a c j.val
  rw [exactCast _ lo hi]
  rfl

#axiomsClean originalClosed_end

attribute [local irreducible] candidateClosedOutputIntsRun candidateClosedCastBF16Run candidateClosedReturnRun

theorem candidateClosed_indices {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "candidate_vstack" j.val).read .int=BoundaryPair a c j) (j : Fin 4) :
    ((candidateClosedOutputIntsRun 4 M s).val.mem "candidate_vcat" j.val).read .int=boundaryWord a c j.val := by
  rw [candidateClosedOutputInts_cell 4 M s j,Cell.read_same]
  by_cases first : j.val < 1
  · simp [first,boundaryWord]
  · by_cases marked : j.val < 3
    · have small : j.val-1<2 := by omega
      have mod : (j.val-1)%2=j.val-1 := Nat.mod_eq_of_lt (small.trans_le (by decide))
      have src : (s.mem "candidate_vstack" (j.val-1)).read .int=BoundaryPair a c ⟨j.val-1,small⟩ :=
        pair ⟨j.val-1,small⟩
      simp only [first,marked,if_false,if_true,mod,src]
      exact boundaryPair_word a c j.val first marked
    · have n1 : j.val≠1 := by omega
      have n2 : j.val≠2 := by omega
      simp [boundaryWord,first,n1,n2,marked]

def candidateClosedEndCode :=
  candidateClosedOutputInts.surfaceBody ++ candidateClosedCastBF16.surfaceBody ++ candidateClosedReturn.surfaceBody

def candidateClosedEndWrites : List Window :=
  [("candidate_vcat",4), ("candidate_vto_copy_1",4), ("out",4)]

theorem candidateClosed_end {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "candidate_vstack" j.val).read .int=BoundaryPair a c j)
    (b : RegionName→Nat) (bounds : FinalBounds 4 Bool.false b)
     :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateClosedEndCode s t ∧ Frames candidateClosedEndWrites s t ∧
      ∀ j : Fin 4, t.mem "out" j.val=CastWord M a c j.val := by
  let step0 := candidateClosedOutputIntsRun 4 M s
  have trace0 : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateClosedOutputInts.surfaceBody s step0.val :=
    ⟨step0.property,candidateClosedOutputInts_safe 4 M s b bounds.newInt bounds.stack ⟩
  have frame0 : Frames [("candidate_vcat",4)] s step0.val :=
    one_write _ _ (candidateClosedOutputInts_frame 4 M s)
  let step1 := candidateClosedCastBF16Run 4 M step0.val
  have trace1 : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateClosedCastBF16.surfaceBody step0.val step1.val :=
    ⟨step1.property,candidateClosedCastBF16_safe 4 M step0.val b bounds.newInt bounds.newBF16⟩
  have frame1 : Frames [("candidate_vto_copy_1",4)] step0.val step1.val :=
    one_write _ _ (candidateClosedCastBF16_frame 4 M step0.val)
  let step2 := candidateClosedReturnRun 4 M step1.val
  have trace2 : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateClosedReturn.surfaceBody step1.val step2.val :=
    ⟨step2.property,candidateClosedReturn_safe 4 M step1.val b bounds.newBF16 bounds.out⟩
  have frame2 : Frames [("out",4)] step1.val step2.val :=
    one_write _ _ (candidateClosedReturn_frame 4 M step1.val)
  refine ⟨step2.val,trace0.concat (trace1.concat (trace2)),frame0.append (frame1.append (frame2)),?_⟩
  intro j
  rw [candidateClosedReturn_cell 4 M step1.val j,
    candidateClosedCastBF16_cell 4 M step0.val j,
    Cell.read_same,
    candidateClosed_indices M s a c pair j]
  rfl

#axiomsClean candidateClosed_end

end
end VeriTile.Triton.FP.MTPBoundary

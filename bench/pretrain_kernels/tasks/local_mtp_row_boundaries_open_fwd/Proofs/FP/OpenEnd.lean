import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.OutputBase
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_open_fwd.Proofs.FP.OpenCast
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.DenseOutput

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Window Frames Outside)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7250000

attribute [local irreducible] originalOpenOutputIntsRun originalOpenCast64Run originalOpenCastBF16Run originalOpenReturnRun

theorem originalOpen_indices {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "vsort_value" j.val).read .int=BoundaryPair a c j) (constants : ConstantWords s) (j : Fin 5) :
    ((originalOpenOutputIntsRun 5 M s).val.mem "vcat" j.val).read .int=boundaryWord a c j.val := by
  rw [originalOpenOutputInts_cell 5 M s j,Cell.read_same]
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
      have last := constants ⟨(j.val-3)%2,Nat.mod_lt _ (by decide)⟩
      simpa only [boundaryWord,first,n1,n2,marked,if_false,Fin.val_mk] using last

def originalOpenEndCode :=
  originalOpenOutputInts.surfaceBody ++ originalOpenCast64.surfaceBody ++ originalOpenCastBF16.surfaceBody ++ originalOpenReturn.surfaceBody

def originalOpenEndWrites : List Window :=
  [("vcat",5), ("vto_copy",5), ("vto_copy_1",5), ("out",5)]

theorem originalOpen_end {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "vsort_value" j.val).read .int=BoundaryPair a c j) (constants : ConstantWords s)
    (b : RegionName→Nat) (bounds : FinalBounds 5 Bool.true b)
    (exactCast : SmallFP64Cast M) :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b originalOpenEndCode s t ∧ Frames originalOpenEndWrites s t ∧
      ∀ j : Fin 5, t.mem "out" j.val=CastWord M a c j.val := by
  let step0 := originalOpenOutputIntsRun 5 M s
  have trace0 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalOpenOutputInts.surfaceBody s step0.val :=
    ⟨step0.property,originalOpenOutputInts_safe 5 M s b bounds.oldInt bounds.sorted (bounds.constant rfl)⟩
  have frame0 : Frames [("vcat",5)] s step0.val :=
    one_write _ _ (originalOpenOutputInts_frame 5 M s)
  let step1 := originalOpenCast64Run 5 M step0.val
  have trace1 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalOpenCast64.surfaceBody step0.val step1.val :=
    ⟨step1.property,originalOpenCast64_safe 5 M step0.val b bounds.oldInt bounds.old64⟩
  have frame1 : Frames [("vto_copy",5)] step0.val step1.val :=
    one_write _ _ (originalOpenCast64_frame 5 M step0.val)
  let step2 := originalOpenCastBF16Run 5 M step1.val
  have trace2 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalOpenCastBF16.surfaceBody step1.val step2.val :=
    ⟨step2.property,originalOpenCastBF16_safe 5 M step1.val b bounds.old64 bounds.oldBF16⟩
  have frame2 : Frames [("vto_copy_1",5)] step1.val step2.val :=
    one_write _ _ (originalOpenCastBF16_frame 5 M step1.val)
  let step3 := originalOpenReturnRun 5 M step2.val
  have trace3 : VeriTile.Triton.FP.StableTopKScratch.Trace M b originalOpenReturn.surfaceBody step2.val step3.val :=
    ⟨step3.property,originalOpenReturn_safe 5 M step2.val b bounds.oldBF16 bounds.out⟩
  have frame3 : Frames [("out",5)] step2.val step3.val :=
    one_write _ _ (originalOpenReturn_frame 5 M step2.val)
  refine ⟨step3.val,trace0.concat (trace1.concat (trace2.concat (trace3))),frame0.append (frame1.append (frame2.append (frame3))),?_⟩
  intro j
  rw [originalOpenReturn_cell 5 M step2.val j,
    originalOpenCastBF16_cell 5 M step1.val j,
    Cell.read_same,
    originalOpenCast64_cell 5 M step0.val j,
    Cell.read_same,
    originalOpen_indices M s a c pair constants j]
  obtain ⟨lo,hi⟩ := boundaryWord_small a c j.val
  rw [exactCast _ lo hi]
  rfl

#axiomsClean originalOpen_end

attribute [local irreducible] candidateOpenOutputIntsRun candidateOpenCastBF16Run candidateOpenReturnRun

theorem candidateOpen_indices {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "candidate_vstack" j.val).read .int=BoundaryPair a c j) (constants : ConstantWords s) (j : Fin 5) :
    ((candidateOpenOutputIntsRun 5 M s).val.mem "candidate_vcat" j.val).read .int=boundaryWord a c j.val := by
  rw [candidateOpenOutputInts_cell 5 M s j,Cell.read_same]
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
      have last := constants ⟨(j.val-3)%2,Nat.mod_lt _ (by decide)⟩
      simpa only [boundaryWord,first,n1,n2,marked,if_false,Fin.val_mk] using last

def candidateOpenEndCode :=
  candidateOpenOutputInts.surfaceBody ++ candidateOpenCastBF16.surfaceBody ++ candidateOpenReturn.surfaceBody

def candidateOpenEndWrites : List Window :=
  [("candidate_vcat",5), ("candidate_vto_copy_1",5), ("out",5)]

theorem candidateOpen_end {α : Type} [Inhabited α] (M : Algebra α) (s : State α) (a c : Lane)
    (pair : ∀ j : Fin 2, (s.mem "candidate_vstack" j.val).read .int=BoundaryPair a c j) (constants : ConstantWords s)
    (b : RegionName→Nat) (bounds : FinalBounds 5 Bool.true b)
     :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateOpenEndCode s t ∧ Frames candidateOpenEndWrites s t ∧
      ∀ j : Fin 5, t.mem "out" j.val=CastWord M a c j.val := by
  let step0 := candidateOpenOutputIntsRun 5 M s
  have trace0 : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateOpenOutputInts.surfaceBody s step0.val :=
    ⟨step0.property,candidateOpenOutputInts_safe 5 M s b bounds.newInt bounds.stack (bounds.constant rfl)⟩
  have frame0 : Frames [("candidate_vcat",5)] s step0.val :=
    one_write _ _ (candidateOpenOutputInts_frame 5 M s)
  let step1 := candidateOpenCastBF16Run 5 M step0.val
  have trace1 : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateOpenCastBF16.surfaceBody step0.val step1.val :=
    ⟨step1.property,candidateOpenCastBF16_safe 5 M step0.val b bounds.newInt bounds.newBF16⟩
  have frame1 : Frames [("candidate_vto_copy_1",5)] step0.val step1.val :=
    one_write _ _ (candidateOpenCastBF16_frame 5 M step0.val)
  let step2 := candidateOpenReturnRun 5 M step1.val
  have trace2 : VeriTile.Triton.FP.StableTopKScratch.Trace M b candidateOpenReturn.surfaceBody step1.val step2.val :=
    ⟨step2.property,candidateOpenReturn_safe 5 M step1.val b bounds.newBF16 bounds.out⟩
  have frame2 : Frames [("out",5)] step1.val step2.val :=
    one_write _ _ (candidateOpenReturn_frame 5 M step1.val)
  refine ⟨step2.val,trace0.concat (trace1.concat (trace2)),frame0.append (frame1.append (frame2)),?_⟩
  intro j
  rw [candidateOpenReturn_cell 5 M step1.val j,
    candidateOpenCastBF16_cell 5 M step0.val j,
    Cell.read_same,
    candidateOpen_indices M s a c pair constants j]
  rfl

#axiomsClean candidateOpen_end

end
end VeriTile.Triton.FP.MTPBoundary

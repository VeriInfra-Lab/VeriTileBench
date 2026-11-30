import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalPolynomialTrace
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.CandidatePolynomialTrace

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.PolynomialAgreement

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15500000

/-- A slice of the candidate scratch matrix holds the same cells as the corresponding original matrix. -/
def Agree (width : Nat) (g : Fin 4) (src dst : RegionName) (s t : State Carrier) : Prop :=
  ∀ i < width, t.mem dst (g.val * width + i) = s.mem src i

private theorem gram_word (rest : Algebra Carrier) (g : Fin 4) (old new : RegionName)
    (s t : State Carrier) (same : Agree 32768 g old new s t) (i : TileIndex [128,128]) :
    CandidateGram.Parameterized.gramBlock rest new t g i = OriginalGram.Parameterized.gram rest old s i := by
  have lhs : CandidateGram.Parameterized.lhsBlock new t g = OriginalGram.Parameterized.lhs old s := by
    funext j
    have row := j.1.isLt
    have lane := j.2.1.isLt
    unfold CandidateGram.Parameterized.lhsBlock OriginalGram.Parameterized.lhs
    have eq := same (j.1.val * 256 + j.2.1.val) (by omega)
    rw [Nat.add_assoc,eq]
  have rhs : CandidateGram.Parameterized.rhsBlock new t g = OriginalGram.Parameterized.rhs old s := by
    funext j
    have row := j.2.1.isLt
    have lane := j.1.isLt
    unfold CandidateGram.Parameterized.rhsBlock OriginalGram.Parameterized.rhs
    have eq := same (j.2.1.val * 256 + j.1.val) (by omega)
    rw [Nat.add_assoc,eq]
  simp only [CandidateGram.Parameterized.gramBlock,OriginalGram.Parameterized.gram,lhs,rhs]

private theorem square_word (rest : Algebra Carrier) (g : Fin 4) (old new : RegionName)
    (s t : State Carrier) (same : Agree 16384 g old new s t) (i : TileIndex [128,128]) :
    CandidateSquareAffine.Parameterized.resultCell rest new t g i =
      OriginalSquareAffine.Parameterized.resultCell rest old s i := by
  have cells : CandidateSquareAffine.Parameterized.block new t g = OriginalSquareAffine.Parameterized.block old s := by
    funext j
    have row := j.1.isLt
    have col := j.2.1.isLt
    unfold CandidateSquareAffine.Parameterized.block OriginalSquareAffine.Parameterized.block
    have eq := same (j.1.val * 128 + j.2.1.val) (by omega)
    rw [Nat.add_assoc,eq]
  simp only [CandidateSquareAffine.Parameterized.resultCell,OriginalSquareAffine.Parameterized.resultCell,
    OriginalSquareAffine.affine,cells]

private theorem update_word (rest : Algebra Carrier) (g : Fin 4) (oldMatrix newMatrix oldUpdate newUpdate : RegionName)
    (s t : State Carrier) (sameMatrix : Agree 16384 g oldMatrix newMatrix s t)
    (sameUpdate : Agree 32768 g oldUpdate newUpdate s t) (i : TileIndex [128,256]) :
    CandidateRectangularUpdate.Parameterized.resultCell rest newMatrix newUpdate t g i =
      OriginalRectangularUpdate.Parameterized.resultCell rest oldMatrix oldUpdate s i := by
  have square : CandidateRectangularUpdate.Parameterized.square newMatrix t g =
      OriginalRectangularUpdate.Parameterized.square oldMatrix s := by
    funext j
    have row := j.1.isLt
    have col := j.2.1.isLt
    unfold CandidateRectangularUpdate.Parameterized.square OriginalRectangularUpdate.Parameterized.square
    have eq := sameMatrix (j.1.val * 128 + j.2.1.val) (by omega)
    rw [Nat.add_assoc,eq]
  have rectangular : CandidateRectangularUpdate.Parameterized.rectangular newUpdate t g =
      OriginalRectangularUpdate.Parameterized.rectangular oldUpdate s := by
    funext j
    have row := j.1.isLt
    have col := j.2.1.isLt
    unfold CandidateRectangularUpdate.Parameterized.rectangular OriginalRectangularUpdate.Parameterized.rectangular
    have eq := sameUpdate (j.1.val * 256 + j.2.1.val) (by omega)
    rw [Nat.add_assoc,eq]
  simp only [CandidateRectangularUpdate.Parameterized.resultCell,OriginalRectangularUpdate.Parameterized.resultCell,
    OriginalRectangularUpdate.affine,square,rectangular]

private theorem agree_square_matrix (g : Fin 4) (src dst : RegionName) (s t : State Carrier)
    (cells : ∀ i j : Fin 128,
      t.mem dst (g.val * 16384 + (i.val * 128 + j.val)) = s.mem src (i.val * 128 + j.val)) :
    Agree 16384 g src dst s t := by
  intro offset within
  let i : Fin 128 := ⟨offset / 128, by omega⟩
  let j : Fin 128 := ⟨offset % 128, Nat.mod_lt _ (by decide)⟩
  have address : i.val * 128 + j.val = offset := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod offset 128
  simpa only [address] using cells i j

def originalWrites (g : Fin 4) (k : Fin 5) : List (RegionName × Nat) :=
  [(OriginalPolynomialStages.gramOutput g k,16384), (OriginalPolynomialStages.squareOutput g k,16384),
    (OriginalPolynomialStages.updateOutput g k,32768)]

def candidateWrites (k : Fin 5) : List (RegionName × Nat) :=
  [(CandidatePolynomialStages.gramOutput k,65536), (CandidatePolynomialStages.squareOutput k,65536),
    (CandidatePolynomialStages.updateOutput k,131072)]

theorem iteration_agrees (rest : Algebra Carrier) (bounds : RegionName → Nat) (g : Fin 4) (k : Fin 5)
    (oldFits : OriginalPolynomialStages.IterationBounds bounds g k) (newFits : CandidatePolynomialStages.IterationBounds bounds k)
    (s t : State Carrier) (inputs : Agree 32768 g (OriginalPolynomialStages.input g k) (CandidatePolynomialStages.input k) s t) :
    ∃ left right,
      Trace (OriginalGram.model rest) bounds
        (StageSources.originalStages[OriginalPolynomialStages.index g k]! ++ StageSources.originalStages[OriginalPolynomialStages.index g k + 1]! ++
          StageSources.originalStages[OriginalPolynomialStages.index g k + 2]!) s left ∧
      Trace (OriginalGram.model rest) bounds
        (StageSources.candidateStages[CandidatePolynomialStages.index k]! ++ StageSources.candidateStages[CandidatePolynomialStages.index k + 1]! ++
          StageSources.candidateStages[CandidatePolynomialStages.index k + 2]!) t right ∧
      Agree 32768 g (OriginalPolynomialStages.updateOutput g k) (CandidatePolynomialStages.updateOutput k) left right ∧
      Frames (originalWrites g k) s left ∧ Frames (candidateWrites k) t right := by
  obtain ⟨a,b,left,oldTrace,oldGram,oldSquare,oldUpdate,oldGramFrame,oldSquareFrame,oldUpdateFrame⟩ :=
    OriginalPolynomialStages.iteration_trace rest bounds g k oldFits s
  obtain ⟨x,y,right,newTrace,newGram,newSquare,newUpdate,newGramFrame,newSquareFrame,newUpdateFrame⟩ :=
    CandidatePolynomialStages.iteration_trace rest bounds k newFits t
  have gramCells : Agree 16384 g (OriginalPolynomialStages.gramOutput g k) (CandidatePolynomialStages.gramOutput k) a x := by
    apply agree_square_matrix
    intro i j
    exact (newGram g i j).trans
      ((gram_word rest g (OriginalPolynomialStages.input g k) (CandidatePolynomialStages.input k) s t inputs _).trans (oldGram i j).symm)
  have squareCells : Agree 16384 g (OriginalPolynomialStages.squareOutput g k) (CandidatePolynomialStages.squareOutput k) b y := by
    apply agree_square_matrix
    intro i j
    exact (newSquare g i j).trans
      ((square_word rest g (OriginalPolynomialStages.gramOutput g k) (CandidatePolynomialStages.gramOutput k) a x gramCells _).trans (oldSquare i j).symm)
  have frameOldGram (i : Nat) : a.mem (OriginalPolynomialStages.input g k) i = s.mem (OriginalPolynomialStages.input g k) i := by
    apply oldGramFrame
    intro window member
    have eq : window = (OriginalPolynomialStages.gramOutput g k,16384) := by simpa using member
    subst window
    exact Or.inl (OriginalPolynomialStages.gram_preserves_input g k)
  have frameOldSquare (i : Nat) : b.mem (OriginalPolynomialStages.input g k) i = a.mem (OriginalPolynomialStages.input g k) i := by
    apply oldSquareFrame
    intro window member
    have eq : window = (OriginalPolynomialStages.squareOutput g k,16384) := by simpa using member
    subst window
    exact Or.inl (OriginalPolynomialStages.square_preserves_input g k)
  have retained : Agree 32768 g (OriginalPolynomialStages.input g k) (CandidatePolynomialStages.input k) b y := by
    intro i fit
    let off := g.val * 32768 + i
    exact (newSquareFrame (CandidatePolynomialStages.input k) off (Or.inl (CandidatePolynomialStages.input_ne_square k))).trans
      ((newGramFrame (CandidatePolynomialStages.input k) off (Or.inl (CandidatePolynomialStages.input_ne_gram k))).trans
        ((inputs i fit).trans ((frameOldSquare i).trans (frameOldGram i)).symm))
  have oldFrame : Frames (originalWrites g k) s left := by
    simpa only [originalWrites,List.singleton_append] using
      oldGramFrame.append (oldSquareFrame.append oldUpdateFrame)
  have newFrame : Frames (candidateWrites k) t right := by
    intro r i outside
    exact (newUpdateFrame r i (outside (CandidatePolynomialStages.updateOutput k,131072) (by simp [candidateWrites]))).trans
      ((newSquareFrame r i (outside (CandidatePolynomialStages.squareOutput k,65536) (by simp [candidateWrites]))).trans
        (newGramFrame r i (outside (CandidatePolynomialStages.gramOutput k,65536) (by simp [candidateWrites]))))
  refine ⟨left,right,oldTrace,newTrace,?_,oldFrame,newFrame⟩
  intro offset within
  let i : Fin 128 := ⟨offset / 256, by omega⟩
  let j : Fin 256 := ⟨offset % 256, Nat.mod_lt _ (by decide)⟩
  have address : i.val * 256 + j.val = offset := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod offset 256
  have tile : FP.DenseTile.matrixIndex 128 256 offset within = (i,j,PUnit.unit) := rfl
  have written := newUpdate g ⟨offset,within⟩
  change right.mem (CandidatePolynomialStages.updateOutput k) (g.val * 32768 + offset) =
    CandidateRectangularUpdate.Parameterized.resultCell rest (CandidatePolynomialStages.squareOutput k) (CandidatePolynomialStages.input k) y g
      (FP.DenseTile.matrixIndex 128 256 offset within) at written
  rw [tile] at written
  have shared := update_word rest g (OriginalPolynomialStages.squareOutput g k) (CandidatePolynomialStages.squareOutput k)
    (OriginalPolynomialStages.input g k) (CandidatePolynomialStages.input k) b y squareCells retained (i,j,PUnit.unit)
  exact written.trans (shared.trans (by simpa only [address] using (oldUpdate i j).symm))

#axiomsClean gram_word
#axiomsClean square_word
#axiomsClean update_word
#axiomsClean iteration_agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.PolynomialAgreement

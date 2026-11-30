import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGramUpdate
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateGramUpdate

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop

noncomputable section

private structure LoopReady (stem : String) (matrix input output : RegionName) (rows cols lanes : Nat)
    (word : FP.Value .bf16) (s : State Word) (counter : Nat) (current : State Word) : Prop where
  axes : MatrixAxes.Ready stem rows cols lanes current
  matrixWords : ∀ i < 55488, current.mem matrix i = Cell.mk .bf16 (store16 zero16)
  inputWords : ∀ i < 107712, current.mem input i = Cell.mk .bf16 (store16 word)
  outputWords : ∀ g < counter, ∀ i : TileIndex [rows,cols],
    current.mem output (address g i) = Cell.mk .bf16 (store16 (grow word))
  frame : Frames [(output,107712)] s current

private theorem address_inside {rows cols : Nat} (rowFit : rows ≤ 136) (colFit : cols ≤ 264)
    (g : Nat) (i : TileIndex [rows,cols]) : address g i < (g + 1) * 35904 := by
  have row := i.1.isLt
  have col := i.2.1.isLt
  unfold address
  omega

attribute [local irreducible] execute in
theorem run_words (rest : Algebra Word) (b : RegionName → Nat) (stem : String)
    (matrix input output : RegionName) (matrixDistinct : matrix ≠ output) (inputDistinct : input ≠ output) (rows cols lanes : Nat)
    (rowFit : rows ≤ 136) (colFit : cols ≤ 264)
    (matrixFit : 55488 ≤ b matrix) (inputFit : 107712 ≤ b input) (outputFit : 107712 ≤ b output)
    (s : State Word) (word : FP.Value .bf16)
    (matrixCells : ∀ i < 55488, s.mem matrix i = Cell.mk .bf16 (store16 zero16))
    (cells : ∀ i < 107712, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 zero16) (to32 word) = zero32) :
    ∃ t, Trace (model rest) b (code stem matrix input output rows cols lanes).surfaceBody s t ∧
      (∀ g < 3, ∀ i : TileIndex [rows,cols], t.mem output (address g i) = Cell.mk .bf16 (store16 (grow word))) ∧
      Frames [(output,107712)] s t := by
  let initial := MatrixAxes.withAxes stem rows cols lanes s
  let invariant := LoopReady stem matrix input output rows cols lanes word s
  have ready : invariant 0 initial :=
    ⟨MatrixAxes.axes_ready stem rows cols lanes s, matrixCells, cells, (by omega), fun _ _ _ => rfl⟩
  let relation := fun k (a c : State Word) => a = c ∧ invariant k a
  have advance : ∀ k a c, k < 3 → relation k a c →
      ∃ x y, Trace (model rest) b (body stem matrix input output rows cols lanes)
          (MatrixAxes.withGroup stem k a) x ∧
        Trace (model rest) b (body stem matrix input output rows cols lanes)
          (MatrixAxes.withGroup stem k c) y ∧ relation (k+1) x y := by
    intro k current other active valid
    obtain ⟨rfl, ih⟩ := valid
    let before := MatrixAxes.withGroup stem k current
    have axes := MatrixAxes.group_ready stem k rows cols lanes current ih.axes
    have idx := MatrixAxes.group_reg stem k current
    let execution := execute rest stem matrix input output rows cols lanes k before axes idx
    let after := execution.val
    have step : Trace (model rest) b (body stem matrix input output rows cols lanes) before after :=
      ⟨execution.property, safe rest stem matrix input output rows cols lanes k before axes idx b rowFit colFit
        active matrixFit inputFit outputFit⟩
    have afterAxes : MatrixAxes.Ready stem rows cols lanes after := by
      exact preservedAxes rest stem matrix input output rows cols lanes k before axes idx
    have unchanged (r : RegionName) (off : Nat)
        (outside : r ≠ output ∨ ∀ i : TileIndex [rows,cols], off ≠ address k i) :
        after.mem r off = current.mem r off :=
      frame rest stem matrix input output rows cols lanes k before axes idx r off outside
    refine ⟨after, after, step, step, rfl, afterAxes, ?_, ?_, ?_, ?_⟩
    · intro i inside
      exact (unchanged matrix i (Or.inl matrixDistinct)).trans (ih.matrixWords i inside)
    · intro i inside
      exact (unchanged input i (Or.inl inputDistinct)).trans (ih.inputWords i inside)
    · intro g earlier i
      by_cases currentGroup : g = k
      · subst g
        exact words rest stem matrix input output rows cols lanes k before axes idx colFit word ih.matrixWords ih.inputWords small i
      · refine (unchanged output (address g i) (Or.inr ?_)).trans (ih.outputWords g (by omega) i)
        intro j
        have hi := address_inside rowFit colFit g i
        unfold address at *
        omega
    · intro r off outside
      apply Eq.trans (unchanged r off ?_) (ih.frame r off outside)
      rcases outside (output,107712) (by simp) with names | upper
      · exact Or.inl names
      · right
        intro i
        have hi := address_inside rowFit colFit k i
        change 107712 ≤ off at upper
        omega
  obtain ⟨t, _, ran, _, _, done⟩ := FA4NativeNorm.paired_loop (model rest) b
    (stem ++ "_group") 3 (body stem matrix input output rows cols lanes) (body stem matrix input output rows cols lanes)
    relation advance initial initial ⟨rfl,ready⟩
  refine ⟨t, ?_, done.outputWords, done.frame⟩
  rw [split]
  exact (MatrixAxes.axes_trace (model rest) b stem rows cols lanes s).concat ran

theorem run_matrix (rest : Algebra Word) (b : RegionName → Nat) (stem : String)
    (matrix input output : RegionName) (matrixDistinct : matrix ≠ output) (inputDistinct : input ≠ output)
    (matrixFit : 55488 ≤ b matrix) (inputFit : 107712 ≤ b input) (outputFit : 107712 ≤ b output)
    (s : State Word) (word : FP.Value .bf16)
    (matrixCells : ∀ i < 55488, s.mem matrix i = Cell.mk .bf16 (store16 zero16))
    (cells : ∀ i < 107712, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 zero16) (to32 word) = zero32) :
    ∃ t, Trace (model rest) b (code stem matrix input output 136 264 136).surfaceBody s t ∧
      (∀ i < 107712, t.mem output i = Cell.mk .bf16 (store16 (grow word))) ∧
      Frames [(output,107712)] s t := by
  obtain ⟨t, ran, words, frame⟩ :=
    run_words rest b stem matrix input output matrixDistinct inputDistinct 136 264 136
      (by decide) (by decide) matrixFit inputFit outputFit
      s word matrixCells cells small
  refine ⟨t, ran, ?_, frame⟩
  intro i inside
  let row : Fin 136 := ⟨i % 35904 / 264, by omega⟩
  let col : Fin 264 := ⟨i % 264, by omega⟩
  have same : address (i / 35904) (rows := 136) (cols := 264) (row,col,PUnit.unit) = i := by
    simp only [address, row, col]
    omega
  rw [← same]
  exact words (i / 35904) (by omega) (row,col,PUnit.unit)

#axiomsClean run_words
#axiomsClean run_matrix

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateGramUpdate

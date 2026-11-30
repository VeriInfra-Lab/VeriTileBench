import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGram
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.PairedLoop

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateGram

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames Outside)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop

noncomputable section

private structure LoopReady (stem : String) (input output : RegionName) (square : Bool) (rows cols lanes : Nat)
    (word : FP.Value .bf16) (s : State Word) (counter : Nat) (current : State Word) : Prop where
  axes : MatrixAxes.Ready stem rows cols lanes current
  inputWords : ∀ i < inputLimit square, current.mem input i = Cell.mk .bf16 (store16 word)
  outputWords : ∀ g < counter, ∀ i : TileIndex [rows,cols],
    current.mem output (address g i) = Cell.mk .bf16 (store16 zero16)
  frame : Frames [(output,55488)] s current

private theorem address_inside {rows cols : Nat} (rowFit : rows ≤ 136) (colFit : cols ≤ 136)
    (g : Nat) (i : TileIndex [rows,cols]) : address g i < (g + 1) * 18496 := by
  have row := i.1.isLt
  have col := i.2.1.isLt
  unfold address
  omega

attribute [local irreducible] executeBody in
theorem run_words (rest : Algebra Word) (b : RegionName → Nat) (stem : String)
    (input output : RegionName) (square : Bool) (distinct : input ≠ output) (rows cols lanes : Nat)
    (rowFit : rows ≤ 136) (colFit : cols ≤ 136)
    (inputFit : inputLimit square ≤ b input) (outputFit : 55488 ≤ b output)
    (s : State Word) (word : FP.Value .bf16)
    (cells : ∀ i < inputLimit square, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 word) (to32 word) = zero32) :
    ∃ t, Trace (model rest) b (code stem input output square rows cols lanes).surfaceBody s t ∧
      (∀ g < 3, ∀ i : TileIndex [rows,cols], t.mem output (address g i) = Cell.mk .bf16 (store16 zero16)) ∧
      Frames [(output,55488)] s t := by
  let initial := MatrixAxes.withAxes stem rows cols lanes s
  let invariant := LoopReady stem input output square rows cols lanes word s
  have ready : invariant 0 initial :=
    ⟨MatrixAxes.axes_ready stem rows cols lanes s, cells, (by omega), fun _ _ _ => rfl⟩
  let relation := fun k (a c : State Word) => a = c ∧ invariant k a
  have advance : ∀ k a c, k < 3 → relation k a c →
      ∃ x y, Trace (model rest) b (body stem input output square rows cols lanes)
          (MatrixAxes.withGroup stem k a) x ∧
        Trace (model rest) b (body stem input output square rows cols lanes)
          (MatrixAxes.withGroup stem k c) y ∧ relation (k+1) x y := by
    intro k current other active valid
    obtain ⟨rfl, ih⟩ := valid
    let before := MatrixAxes.withGroup stem k current
    have axes := MatrixAxes.group_ready stem k rows cols lanes current ih.axes
    have idx := MatrixAxes.group_reg stem k current
    let execution := executeBody rest stem input output square rows cols lanes k before axes idx
    let after := execution.val
    have step : Trace (model rest) b (body stem input output square rows cols lanes) before after :=
      ⟨execution.property, safeBody rest stem input output square rows cols lanes k before axes idx b rowFit colFit
        active inputFit outputFit⟩
    have afterAxes : MatrixAxes.Ready stem rows cols lanes after := by
      exact preservedAxes rest stem input output square rows cols lanes k before axes idx
    have unchanged (r : RegionName) (off : Nat)
        (outside : r ≠ output ∨ ∀ i : TileIndex [rows,cols], off ≠ address k i) :
        after.mem r off = current.mem r off :=
      frameBody rest stem input output square rows cols lanes k before axes idx r off outside
    refine ⟨after, after, step, step, rfl, afterAxes, ?_, ?_, ?_⟩
    · intro i inside
      exact (unchanged input i (Or.inl distinct)).trans (ih.inputWords i inside)
    · intro g earlier i
      by_cases currentGroup : g = k
      · subst g
        exact wordsBody rest stem input output square rows cols lanes k before axes idx colFit word ih.inputWords small i
      · refine (unchanged output (address g i) (Or.inr ?_)).trans (ih.outputWords g (by omega) i)
        intro j
        have hi := address_inside rowFit colFit g i
        unfold address at *
        omega
    · intro r off outside
      apply Eq.trans (unchanged r off ?_) (ih.frame r off outside)
      rcases outside (output,55488) (by simp) with names | upper
      · exact Or.inl names
      · right
        intro i
        have hi := address_inside rowFit colFit k i
        change 55488 ≤ off at upper
        omega
  obtain ⟨t, _, ran, _, _, done⟩ := FA4NativeNorm.paired_loop (model rest) b
    (stem ++ "_group") 3 (body stem input output square rows cols lanes) (body stem input output square rows cols lanes)
    relation advance initial initial ⟨rfl,ready⟩
  refine ⟨t, ?_, done.outputWords, done.frame⟩
  rw [split]
  exact (MatrixAxes.axes_trace (model rest) b stem rows cols lanes s).concat ran

theorem run_matrix (rest : Algebra Word) (b : RegionName → Nat) (stem : String)
    (input output : RegionName) (square : Bool) (distinct : input ≠ output)
    (inputFit : inputLimit square ≤ b input) (outputFit : 55488 ≤ b output)
    (s : State Word) (word : FP.Value .bf16)
    (cells : ∀ i < inputLimit square, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 word) (to32 word) = zero32) :
    ∃ t, Trace (model rest) b (code stem input output square 136 136 (inputCols square)).surfaceBody s t ∧
      (∀ i < 55488, t.mem output i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames [(output,55488)] s t := by
  obtain ⟨t, ran, words, frame⟩ :=
    run_words rest b stem input output square distinct 136 136 (inputCols square) (by decide) (by decide) inputFit outputFit
      s word cells small
  refine ⟨t, ran, ?_, frame⟩
  intro i inside
  let row : Fin 136 := ⟨i % 18496 / 136, by omega⟩
  let col : Fin 136 := ⟨i % 136, by omega⟩
  have same : address (i / 18496) (rows := 136) (cols := 136) (row,col,PUnit.unit) = i := by
    simp only [address, row, col]
    omega
  rw [← same]
  exact words (i / 18496) (by omega) (row,col,PUnit.unit)

#axiomsClean run_words
#axiomsClean run_matrix

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateGram

import bench.bug_detection.tasks.rmsnorm_no_upcast.Proofs.FP.Execution
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Values

namespace VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (witnessState x_cell weight_cell x16 width32 eps32 weight32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem input_at (rest : Algebra Carrier) (rows width : Nat) (i : TileIndex [rows,width]) :
    bfInput (model rest) rows width witnessState i = value16 x16 := by
  simp only [bfInput, x_cell]
  rfl

theorem square_at (rest : Algebra Carrier) (rows width : Nat) (i : TileIndex [rows,width]) :
    squares (model rest) rows width witnessState i = value16 square16 := by
  simp only [squares, input_at]
  exact congrArg value16 squares_bf16

theorem rowsum_at (rest : Algebra Carrier) (rows : Nat) (row : Fin rows) :
    rowSum (model rest) rows 2048 witnessState (row,(0 : Fin 1),PUnit.unit) = value16 saturatedSum := by
  have lanes : (fun j : Fin 2048 => (squares (model rest) rows 2048 witnessState (row,j,PUnit.unit)).1) =
      (fun _ => square16) := by
    funext j
    exact congrArg Prod.fst (square_at rest rows 2048 (row,j,PUnit.unit))
  have folded := congrArg (fun words : Fin 2048 → FP.Value .bf16 => value16
    ((List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (words j)) zero16)) lanes
  exact folded.trans (congrArg value16 saturated_fold)

theorem variance_at (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,1]) :
    variance (model rest) rows 2048 witnessState i = value16 variance16 := by
  rcases i with ⟨row,t,⟨⟩⟩
  have ht : t = 0 := Fin.eq_zero t
  subst t
  let M := model rest
  have total := rowsum_at rest rows row
  have w : M.literal none .real 2048.0 = value32 width32 := by
    rw [show (2048.0 : ℝ)=2048 by norm_num]
    simp [M, model, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model]
  have eps : M.literal none .real 0.000001 = value32 eps32 := by
    simp [M, model, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.model, show (0.000001 : ℝ) ≠ 2048 by norm_num]
  have wide : M.cast (some .fp32) .bf16 .real (value16 saturatedSum) = value32 saturated32 :=
    congrArg value32 saturated_widen
  have divWord : M.binary none .real .div (value32 saturated32) (value32 width32) = value32 width32 :=
    congrArg value32 variance_divide
  have narrow : M.cast none .real .bf16 (value32 width32) = value16 variance16 :=
    congrArg value16 variance_narrow
  have narrowEps : M.cast none .real .bf16 (value32 eps32) = value16 (FP.cast .bf16 .ieeeValue eps32) := rfl
  let combine := fun input => M.cast none .bf16 .bf16
    (M.binary (some .fp32) .bf16 .add
      (M.cast none .real .bf16
        (M.binary none .real .div (M.cast (some .fp32) .bf16 .real input) (M.literal none .real 2048.0)))
      (M.cast none .real .bf16 (M.literal none .real 0.000001)))
  have combined := congrArg combine total
  have reduced : combine (value16 saturatedSum) = value16 variance16 := by
    dsimp only [combine]
    rw [wide, w, divWord, narrow, eps, narrowEps]
    exact congrArg value16 variance_add_eps
  exact combined.trans reduced

theorem inverse_at (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,1]) :
    inverse (model rest) rows 2048 witnessState i = value16 inverse16 := by
  have widened : (model rest).cast (some .fp32) .bf16 .real (value16 variance16) = value32 width32 :=
    congrArg value32 variance_widen
  simp only [inverse, variance_at, widened, inverse_word]
  exact congrArg value16 inverse_narrow

theorem normalized_at (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,2048]) :
    normalized (model rest) rows 2048 witnessState i = value16 normalized16 := by
  have inv := inverse_at rest rows (i.1,(0 : Fin 1),PUnit.unit)
  simp only [normalized, input_at, inv]
  exact congrArg value16 normalized_word

theorem result_value (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,2048]) :
    result (model rest) rows 2048 witnessState i = value16 output16 := by
  have weight : (model rest).cast none .real .bf16
      ((model rest).fp32Load (value32 weight32)) = value16 weight16 :=
    congrArg value16 weight_narrow
  simp only [result, normalized_at, weight_cell, weight]
  exact congrArg value16 result_word

#axiomsClean input_at
#axiomsClean square_at
#axiomsClean rowsum_at
#axiomsClean variance_at
#axiomsClean inverse_at
#axiomsClean normalized_at
#axiomsClean result_value
end
end VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph

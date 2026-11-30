import bench.bug_detection.tasks.rmsnorm_layernorm_swap.Proofs.FP.Execution
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Values

namespace VeriTile.Bench.BugDetection.rmsnorm_layernorm_swap.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (witnessState widenedInput x32 width32 weight32 eps32 weight_cell)
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 9000000

theorem sum_input_at (rest : Algebra Carrier) (rows : Nat) (row : Fin rows) :
    (model rest).reduceSum (some .fp32) (shape := [rows,2048]) 1 Bool.true
      (widenedInput (model rest) rows 2048 witnessState)
      (row,(0 : Fin 1),PUnit.unit) = value32 meanSum := by
  let f := widenedInput (model rest) rows 2048 witnessState
  have lanes : (fun j : Fin 2048 => (f (row,j,PUnit.unit)).2) = (fun _ => x32) := by
    funext j
    exact congrArg Prod.snd (VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.widened_at (baseRest rest) rows 2048 (row,j,PUnit.unit))
  have folded := congrArg (fun words : Fin 2048 → FP.Value .fp32 => value32
    ((List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row (baseRest rest) (some .fp32) f row).trans
    (folded.trans (congrArg value32 mean_sum))

theorem center_at (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,2048]) :
    centered (model rest) rows 2048 2048 witnessState i = value32 zero32 := by
  have divWord : (model rest).binary (some .fp32) .real .div (value32 meanSum) (value32 width32) =
      value32 x32 := congrArg value32 mean_divide
  have f : widenedInput (model rest) rows 2048 witnessState i = value32 x32 :=
    VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.widened_at (baseRest rest) rows 2048 i
  have s := sum_input_at rest rows i.1
  have w : (model rest).literal (some .fp32) .real ((2048 : Nat) : ℝ) = value32 width32 := by
    rw [show ((2048 : Nat) : ℝ) = (2048 : ℝ) by norm_num]
    exact VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.width_literal (baseRest rest)
  unfold centered
  dsimp only
  rw [f, s, w, divWord]
  exact congrArg value32 center_sub

theorem square_at (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,2048]) :
    squareLanes (model rest) rows 2048 2048 witnessState i = value32 zero32 := by
  rw [squareLanes, center_at rest rows i]
  exact congrArg value32 zero_mul_zero

theorem all_zero_sum (n : Nat) :
    (List.finRange n).foldl (fun acc _ => FP.add .ieeeValue acc zero32) zero32 = zero32 :=
  fold_fixed _ _ _ (fun _ _ => zero_add_zero)

theorem sum_centered_at (rest : Algebra Carrier) (rows : Nat) (row : Fin rows) :
    centeredSum (model rest) rows 2048 2048 witnessState (row,(0 : Fin 1),PUnit.unit) = value32 zero32 := by
  let f := squareLanes (model rest) rows 2048 2048 witnessState
  have lanes : (fun j : Fin 2048 => (f (row,j,PUnit.unit)).2) = (fun _ => zero32) := by
    funext j
    exact congrArg Prod.snd (square_at rest rows (row,j,PUnit.unit))
  have folded := congrArg (fun words : Fin 2048 → FP.Value .fp32 => value32
    ((List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row (baseRest rest) (some .fp32) f row).trans
    (folded.trans (congrArg value32 (all_zero_sum 2048)))

theorem result_value (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,2048]) :
    result (model rest) rows 2048 2048 witnessState i = value16 zero16 := by
  have divisor : (model rest).literal (some .fp32) .real 2048.0 = value32 width32 := by
    rw [show (2048.0 : ℝ) = 2048 by norm_num]
    exact VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.width_literal (baseRest rest)
  have eps : (model rest).literal (some .fp32) .real 0.000001 = value32 eps32 :=
    VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.eps_literal (baseRest rest)
  have divWord : (model rest).binary (some .fp32) .real .div (value32 zero32) (value32 width32) =
      value32 zero32 := congrArg value32 zero_div_width
  have variance : (model rest).binary (some .fp32) .real .add (value32 zero32) (value32 eps32) =
      value32 eps32 := congrArg value32 zero_add_epsilon
  have zWord : (model rest).binary (some .fp32) .real .mul (value32 zero32) (value32 centeredReciprocal) =
      value32 zero32 := congrArg value32 centered_zero
  have yWord : (model rest).binary (some .fp32) .real .mul
      ((model rest).fp32Load (value32 weight32)) (value32 zero32) = value32 zero32 :=
    congrArg value32 weight_mul_zero
  have sum := sum_centered_at rest rows i.1
  simp only [result, sum, divisor, eps, divWord, variance, epsilon_rsqrt,
    center_at, zWord, weight_cell, yWord]
  exact congrArg value16 cast_zero

#axiomsClean sum_input_at
#axiomsClean center_at
#axiomsClean square_at
#axiomsClean all_zero_sum
#axiomsClean sum_centered_at
#axiomsClean result_value
end
end VeriTile.Bench.BugDetection.rmsnorm_layernorm_swap.SourceGraph

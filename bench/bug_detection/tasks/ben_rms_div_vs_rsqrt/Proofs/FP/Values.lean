import bench.bug_detection.tasks.ben_rms_div_vs_rsqrt.Proofs.FP.Execution
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Bench.BugDetection.ben_rms_div_vs_rsqrt.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (offset widenedInput sumSquares width32 eps32)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 11000000

def witnessState : State Carrier where
  mem := fun q off =>
    if q="x" then Cell.mk .bf16 (value16 (sampleWord (off%2048)))
    else if q="weight" then Cell.mk .real (value32 weightWord)
    else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

theorem matrix_cell (rows : Nat) (i : TileIndex [rows,2048]) :
    (witnessState.mem "x" (offset i)).read .bf16 = value16 (sampleWord i.2.1.val) := by
  have remainder : (offset i)%2048=i.2.1.val := by
    simp only [offset]
    omega
  simp [witnessState,remainder]

theorem weight_cell (off : Nat) :
    (witnessState.mem "weight" off).read .real = value32 weightWord := by
  simp [witnessState]

theorem widened_word (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,2048]) :
    widenedInput (model rest) rows 2048 witnessState i =
      value32 (FP.cast .fp32 .ieeeValue (sampleWord i.2.1.val)) := by
  simp only [widenedInput, matrix_cell]
  rfl

def squares (rest : Algebra Carrier) (rows : Nat) : Values Carrier .real [rows,2048] :=
  fun i => (model rest).binary (some .fp32) .real .mul
    (widenedInput (model rest) rows 2048 witnessState i)
    (widenedInput (model rest) rows 2048 witnessState i)

theorem square_lane (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,2048]) :
    squares rest rows i = value32 (squareAtColumn i.2.1.val) := by
  simp only [squares, widened_word]
  rfl

theorem total_at (rest : Algebra Carrier) (rows : Nat) (r : Fin rows) :
    sumSquares (model rest) rows 2048 witnessState (r,(0 : Fin 1),PUnit.unit) = value32 totalWord := by
  have lanes : (fun j : Fin 2048 => (squares rest rows (r,j,PUnit.unit)).2) =
      (fun j => squareAtColumn j.val) := by
    funext j
    exact congrArg Prod.snd (square_lane rest rows (r,j,PUnit.unit))
  have fold := congrArg (fun words : Fin 2048 → FP.Value .fp32 => value32
    ((List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row rest (some .fp32) (squares rest rows) r).trans
    (fold.trans (congrArg value32 sum_of_squares))

theorem normalized_first (rest : Algebra Carrier) (candidate : Bool) (rows : Nat) (r : Fin rows)
    (j : Fin 2048) (first : j.val=0) :
    normalized (model rest) candidate rows 2048 witnessState (r,j,PUnit.unit) =
      value32 (normalizedWord candidate) := by
  let M := model rest
  have divisor : M.literal (some .fp32) .real 2048.0 = value32 width32 := by
    rw [show (2048.0 : ℝ)=2048 by norm_num]
    exact VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.width_literal rest
  have epsilon : M.literal (some .fp32) .real 0.000001 = value32 eps32 :=
    VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.eps_literal rest
  have mean : M.binary (some .fp32) .real .div (value32 totalWord) (value32 width32) =
      value32 varianceWord := congrArg value32 divide_width
  have variance : M.binary (some .fp32) .real .add (value32 varianceWord) (value32 eps32) =
      value32 varianceWord := congrArg value32 add_eps
  have rowSum := total_at rest rows r
  have widen : widenedInput M rows 2048 witnessState (r,j,PUnit.unit)=value32 firstF32 := by
    rw [widened_word]
    change value32 (FP.cast .fp32 .ieeeValue (sampleWord j.val)) = _
    rw [first, input_cast]
  dsimp only [M] at divisor epsilon mean variance widen
  cases candidate
  · simp only [normalized, rowSum, divisor, mean, epsilon, variance, widen, Bool.false_eq_true,
      if_false, reciprocal_word]
    exact congrArg value32 original_norm
  · simp only [normalized, rowSum, divisor, mean, epsilon, variance, widen, if_true, root_word]
    exact congrArg value32 candidate_norm

theorem weighted_cast (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).cast none .real .bf16
      ((model rest).binary (some .fp32) .real .mul (value32 a) (value32 b)) =
      value16 (FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue a b)) := rfl

theorem result_first (rest : Algebra Carrier) (candidate : Bool) (rows : Nat)
    (r : Fin rows) (j : Fin 2048) (first : j.val=0) :
    result (model rest) candidate rows 2048 witnessState (r,j,PUnit.unit) = value16 (expected candidate) := by
  have z := normalized_first rest candidate rows r j first
  have w : (model rest).fp32Load ((witnessState.mem "weight" j.val).read .real) = value32 weightWord := by
    rw [weight_cell]
    rfl
  simp only [result, z, w]
  exact (weighted_cast rest weightWord (normalizedWord candidate)).trans (congrArg value16 (final_round candidate))

#axiomsClean matrix_cell
#axiomsClean weight_cell
#axiomsClean widened_word
#axiomsClean square_lane
#axiomsClean total_at
#axiomsClean normalized_first
#axiomsClean weighted_cast
#axiomsClean result_first
end
end VeriTile.Bench.BugDetection.ben_rms_div_vs_rsqrt.SourceGraph

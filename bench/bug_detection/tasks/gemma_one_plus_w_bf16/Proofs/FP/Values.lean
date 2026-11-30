import bench.bug_detection.tasks.gemma_one_plus_w_bf16.Proofs.FP.Execution
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph
  (offset widenedInput normalized sumSquares x16 width32 totalSquare eps32 square invRMS weight32)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def witnessState : State Carrier where
  mem := fun q off =>
    if q="x" then Cell.mk .bf16 (value16 (sampleWord (off%2048)))
    else if q="weight" then Cell.mk .real (value32 weight32)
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
    (witnessState.mem "weight" off).read .real = value32 weight32 := by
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
    squares rest rows i = value32 (squareAt i.2.1) := by
  simp only [squares, widened_word]
  rfl

theorem total_at (rest : Algebra Carrier) (rows : Nat) (r : Fin rows) :
    sumSquares (model rest) rows 2048 witnessState (r,(0 : Fin 1),PUnit.unit) = value32 totalSquare := by
  have lanes : (fun j : Fin 2048 => (squares rest rows (r,j,PUnit.unit)).2) =
      (fun j => squareAt j) := by
    funext j
    exact congrArg Prod.snd (square_lane rest rows (r,j,PUnit.unit))
  have fold := congrArg (fun words : Fin 2048 → FP.Value .fp32 => value32
    ((List.finRange 2048).foldl (fun acc j => FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row rest (some .fp32) (squares rest rows) r).trans
    (fold.trans (congrArg value32 sum_of_squares))

theorem normalized_first (rest : Algebra Carrier) (rows : Nat) (r : Fin rows) (j : Fin 2048)
    (first : j.val=0) :
    normalized (model rest) rows 2048 2048.0 witnessState (r,j,PUnit.unit) = value32 tinyNormalized := by
  have divisor : (model rest).literal (some .fp32) .real 2048.0 = value32 width32 := by
    rw [show (2048.0 : ℝ)=2048 by norm_num]
    exact VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.width_literal rest
  have mean : (model rest).binary (some .fp32) .real .div (value32 totalSquare) (value32 width32) =
      value32 square := congrArg value32 VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.width_divide
  have variance : (model rest).binary (some .fp32) .real .add (value32 square) (value32 eps32) =
      value32 square := congrArg value32 VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.epsilon_rounds_away
  have rowSum := total_at rest rows r
  simp only [normalized, rowSum, widened_word, divisor, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.eps_literal,
    mean, variance, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.rsqrt_word, sampleWord, first, ↓reduceIte, tiny_widen]
  exact congrArg value32 tiny_normalized

theorem scale_at (rest : Algebra Carrier) (j : Nat) :
    gemmaScale (model rest) witnessState j = value32 effectiveWeight := by
  simp only [gemmaScale, literal_one_at, weight_cell]
  exact congrArg value32 scale_word

def expected (candidate : Bool) : FP.Value .bf16 :=
  if candidate then zero16 else originalWord

theorem multiply_before_cast (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).cast none .real .bf16
      ((model rest).binary (some .fp32) .real .mul (value32 a) (value32 b)) =
      value16 (FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue a b)) := rfl

theorem cast_before_multiply (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary none .bf16 .mul ((model rest).cast none .real .bf16 (value32 a))
      ((model rest).cast none .real .bf16 (value32 b)) =
      value16 (FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue a) (FP.cast .bf16 .ieeeValue b)) := rfl

theorem result_first (rest : Algebra Carrier) (candidate : Bool) (rows : Nat)
    (r : Fin rows) (j : Fin 2048) (first : j.val=0) :
    result (model rest) candidate rows 2048 witnessState (r,j,PUnit.unit) = value16 (expected candidate) := by
  let M := model rest
  have z := normalized_first rest rows r j first
  have w := scale_at rest j.val
  cases candidate
  · let combine := fun x scale => M.cast none .real .bf16 (M.binary (some .fp32) .real .mul x scale)
    have computed := congrArg₂ combine z w
    have value := (multiply_before_cast rest tinyNormalized effectiveWeight).trans
      (congrArg value16 original_word)
    change combine (normalized (model rest) rows 2048 2048.0 witnessState (r,j,PUnit.unit))
      (gemmaScale (model rest) witnessState j.val) = value16 originalWord
    exact computed.trans value
  · let combine := fun x scale =>
      M.binary none .bf16 .mul (M.cast none .real .bf16 x) (M.cast none .real .bf16 scale)
    have computed := congrArg₂ combine z w
    have value := (cast_before_multiply rest tinyNormalized effectiveWeight).trans
      (congrArg value16 candidate_word)
    change combine (normalized (model rest) rows 2048 2048.0 witnessState (r,j,PUnit.unit))
      (gemmaScale (model rest) witnessState j.val) = value16 zero16
    exact computed.trans value

#axiomsClean matrix_cell
#axiomsClean weight_cell
#axiomsClean widened_word
#axiomsClean square_lane
#axiomsClean total_at
#axiomsClean normalized_first
#axiomsClean scale_at
#axiomsClean multiply_before_cast
#axiomsClean cast_before_multiply
#axiomsClean result_first
end
end VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph

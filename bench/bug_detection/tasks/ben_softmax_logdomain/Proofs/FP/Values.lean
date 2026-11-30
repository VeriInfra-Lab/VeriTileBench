import bench.bug_detection.tasks.ben_softmax_logdomain.Proofs.FP.Execution
import bench.bug_detection.tasks.ben_softmax_logdomain.Proofs.FP.Words

namespace VeriTile.Triton.FP.LogSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero16 zero32 maximum_row sum_row)
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 900000

def witnessState : State Carrier where
  mem := fun q off =>
    if q="x" then Cell.mk .bf16 (value16 (sample (off%256)))
    else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

theorem matrix_cell (rows : Nat) (i : TileIndex [rows,256]) :
    (witnessState.mem "x" (offset i)).read .bf16 = value16 (sample i.2.1.val) := by
  have remainder : (offset i)%256=i.2.1.val := by
    simp only [offset]
    omega
  simp [witnessState,remainder]

theorem widened_lane (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,256]) :
    widen (model rest) rows 256 witnessState i = value32 (input32 i.2.1.val) := by
  simp only [widen,matrix_cell]
  exact congrArg value32 (widen_word i.2.1.val)

theorem maximum_at (rest : Algebra Carrier) (rows : Nat) (r : Fin rows) :
    maxima (model rest) rows 256 witnessState (r,(0 : Fin 1),PUnit.unit) = value32 zero32 := by
  have lanes : (fun j : Fin 256 => (widen (model rest) rows 256 witnessState (r,j,PUnit.unit)).2) =
      (fun j => input32 j.val) := by
    funext j
    exact congrArg Prod.snd (widened_lane rest rows (r,j,PUnit.unit))
  have fold := congrArg (fun words : Fin 256 → FP.Value .fp32 => value32
    ((List.finRange 256).foldl (fun acc j => FP.MaximumExact.maximumValue acc (words j))
      VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.inf32)) lanes
  exact (maximum_row rest (some .fp32) (widen (model rest) rows 256 witnessState) r).trans
    (fold.trans (congrArg value32 max_words))

theorem centered_lane (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,256]) :
    center (model rest) rows 256 witnessState i = value32 (input32 i.2.1.val) := by
  unfold center
  rw [widened_lane rest rows i,maximum_at rest rows i.1]
  exact congrArg value32 (center_word i.2.1.val)

theorem exponent_at (rest : Algebra Carrier) (rows : Nat) (i : TileIndex [rows,256]) :
    exponent (model rest) rows 256 witnessState i = value32 (exp32 i.2.1.val) := by
  unfold exponent
  rw [centered_lane rest rows i]
  exact exp_lane rest i.2.1.val

theorem total_at (rest : Algebra Carrier) (rows : Nat) (r : Fin rows) :
    totals (model rest) rows 256 witnessState (r,(0 : Fin 1),PUnit.unit) = value32 sumWord := by
  have lanes : (fun j : Fin 256 => (exponent (model rest) rows 256 witnessState (r,j,PUnit.unit)).2) =
      (fun j => exp32 j.val) := by
    funext j
    exact congrArg Prod.snd (exponent_at rest rows (r,j,PUnit.unit))
  have fold := congrArg (fun words : Fin 256 → FP.Value .fp32 => value32
    ((List.finRange 256).foldl (fun acc j => FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row rest (some .fp32) (exponent (model rest) rows 256 witnessState) r).trans
    (fold.trans (congrArg value32 sum_words))

theorem first_output (rest : Algebra Carrier) (candidate : Bool) (rows : Nat)
    (r : Fin rows) (j : Fin 256) (first : j.val=0) :
    result (model rest) candidate rows 256 witnessState (r,j,PUnit.unit) = value16 (outputWord candidate) := by
  have lo : j.val<128 := by omega
  cases candidate
  · unfold result output32
    dsimp only
    rw [if_neg Bool.false_ne_true, total_at rest rows r, exponent_at rest rows (r,j,PUnit.unit)]
    rw [show exp32 j.val=lowExp by simp only [exp32,if_pos lo]]
    exact congrArg value16 original_output_word
  · unfold result output32
    dsimp only
    rw [if_pos rfl, total_at rest rows r, centered_lane rest rows (r,j,PUnit.unit)]
    rw [show input32 j.val=lowFP32 by simp only [input32,if_pos lo], log_total]
    have h : (model rest).binary (some .fp32) .real .sub (value32 lowFP32) (value32 logWord) =
        value32 restoredArg := congrArg value32 restored_arg
    rw [h,exp_restored]
    exact congrArg value16 candidate_output_word

#axiomsClean matrix_cell
#axiomsClean widened_lane
#axiomsClean maximum_at
#axiomsClean centered_lane
#axiomsClean exponent_at
#axiomsClean total_at
#axiomsClean first_output
end
end VeriTile.Triton.FP.LogSoftmax

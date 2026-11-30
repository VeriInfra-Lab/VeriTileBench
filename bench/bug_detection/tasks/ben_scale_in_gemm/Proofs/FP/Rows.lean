import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Sample

namespace VeriTile.Triton.FP.ScaleInGemm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

def actualScores (rest : Algebra Carrier) (candidate : Bool) (n : Nat) : Values Carrier .real [n+2,n+2] :=
  if candidate then candidateScores rest (witnessState (n+2)).mem (n+2) 128 0
  else Generic.scores (model rest) (dotOracle rest) (dot_support rest) Bool.false
    (witnessState (n+2)).mem (n+2) 128 0

theorem score_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (col : Fin (n+2)) :
    actualScores rest candidate n (rowFor n,col,PUnit.unit)=value32 (scoreWord candidate col.val) := by
  let m := model rest
  let q := queries rest candidate n
  let k := Generic.kValues (witnessState (n+2)).mem (n+2) 128 0
  have binding : actualScores rest candidate n (rowFor n,col,PUnit.unit) =
      applyScore m candidate (1<col.val)
        (dotOracle rest q k (rowFor n,col,PUnit.unit))
        (Generic.scale m (dotOracle rest) (dot_support rest)) := by
    cases candidate <;> rfl
  have graph := dot_at rest candidate n col
  have changeWords := congrArg₂ (applyScore m candidate (1<col.val)) graph (model_scale rest)
  exact binding.trans (changeWords.trans (score_scalar rest candidate col.val))

theorem row_maximum (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    (model rest).reduceMax (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (actualScores rest candidate n)
      (rowFor n,(0 : Fin 1),PUnit.unit)=value32 zero32 := by
  have rows :
      (fun j : Fin (n+2) => (actualScores rest candidate n (rowFor n,j,PUnit.unit)).2) =
      (fun j=>scoreWord candidate j.val) := by
    funext j
    exact congrArg Prod.snd (score_at rest candidate n j)
  have fold := congrArg (fun words : Fin (n+2) → FP.Value .fp32 => value32
    ((List.finRange (n+2)).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (words j)) inf32)) rows
  exact (maximum_row rest (some .fp32) (actualScores rest candidate n) (rowFor n)).trans
    (fold.trans (congrArg value32 (row_max n candidate)))

def actualExp (rest : Algebra Carrier) (candidate : Bool) (n : Nat) : Values Carrier .real [n+2,n+2] :=
  let scores := actualScores rest candidate n
  let maxima := (model rest).reduceMax (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true scores
  fun i => (model rest).unary (some .fp32) .exp
    ((model rest).binary (some .fp32) .real .sub (scores i) (maxima (i.1,(0 : Fin 1),PUnit.unit)))

theorem exp_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (col : Fin (n+2)) :
    actualExp rest candidate n (rowFor n,col,PUnit.unit)=value32 (expWord candidate col.val) := by
  unfold actualExp
  dsimp only
  rw [score_at rest candidate n col,row_maximum rest candidate n]
  exact exp_scalar rest candidate col.val

theorem row_total (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    (model rest).reduceSum (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (actualExp rest candidate n)
      (rowFor n,(0 : Fin 1),PUnit.unit)=value32 (totalWord candidate) := by
  have lanes :
      (fun j : Fin (n+2) => (actualExp rest candidate n (rowFor n,j,PUnit.unit)).2) =
      (fun j=>expWord candidate j.val) := by
    funext j
    exact congrArg Prod.snd (exp_at rest candidate n j)
  have fold := congrArg (fun words : Fin (n+2) → FP.Value .fp32 => value32
    ((List.finRange (n+2)).foldl (fun acc j=>FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row rest (some .fp32) (actualExp rest candidate n) (rowFor n)).trans
    (fold.trans (congrArg value32 (row_sum n candidate)))

def actualProbabilities (rest : Algebra Carrier) (candidate : Bool) (n : Nat) : Values Carrier .bf16 [n+2,n+2] :=
  if candidate then candidateProbabilities rest (witnessState (n+2)).mem (n+2) 128 0
  else Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) Bool.false
    (witnessState (n+2)).mem (n+2) 128 0

theorem probability_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (col : Fin (n+2)) :
    actualProbabilities rest candidate n (rowFor n,col,PUnit.unit)=value16 (pWord candidate col.val) := by
  have left : actualProbabilities rest candidate n (rowFor n,col,PUnit.unit) =
      (model rest).cast none .real .bf16 ((model rest).binary (some .fp32) .real .div
        (actualExp rest candidate n (rowFor n,col,PUnit.unit))
        ((model rest).reduceSum (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (actualExp rest candidate n)
          (rowFor n,(0 : Fin 1),PUnit.unit))) := by
    cases candidate <;> rfl
  rw [left,exp_at rest candidate n col,row_total rest candidate n,div_real,narrow_real]
  rfl

theorem lane_result (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    resultValues rest candidate (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,(0:Fin 128),PUnit.unit)=
      value16 (result16 candidate) := by
  let a := actualProbabilities rest candidate n
  let b := Generic.vValues (witnessState (n+2)).mem (n+2) 128 0
  have words := ordered_words rest a b (rowFor n) (0:Fin 128) (fun j=>pWord candidate j.val)
    (fun j=>sparseV j.val) (probability_at rest candidate n) (v_at n)
  have word := words.trans (congrArg value32 (output_sum n candidate))
  have cast : (model rest).cast none .fp32 .bf16
      (dotOracle rest a b (rowFor n,(0:Fin 128),PUnit.unit))=value16 (result16 candidate) := by
    rw [show dotOracle rest a b (rowFor n,(0:Fin 128),PUnit.unit)=value32 (result32 candidate) from word,
      narrow_dot,result_narrow]
  cases candidate <;> exact cast

#axiomsClean score_at
#axiomsClean row_maximum
#axiomsClean row_total
#axiomsClean probability_at
#axiomsClean lane_result
end
end VeriTile.Triton.FP.ScaleInGemm

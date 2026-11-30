import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Graph
import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Sample

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32 zero16 zero32 inf32 maximum_row sum_row narrow_zero ordered_words)
open VeriTile.Triton.FP.FiniteMaskAttention
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

def originalScores (rest : Algebra Carrier) (n : Nat) :=
  Generic.scores (model rest) (dotOracle rest) (dot_support rest) Bool.false
    (witnessState (n+2)).mem (n+2) 128 0

theorem score_original_at (rest : Algebra Carrier) (n : Nat) (col : Fin (n+2)) :
    originalScores rest n (rowFor n,col,PUnit.unit)=value32 (scoreOriginal col.val) := by
  unfold originalScores Generic.scores Generic.dotValues
  simp only [Generic.keyHead,Nat.zero_div]
  rw [dot_at rest n col,model_scale]
  exact score_left rest col.val

theorem score_candidate_at (rest : Algebra Carrier) (n : Nat) (col : Fin (n+2)) :
    candidateScores rest (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,col,PUnit.unit)=
      value16 (scoreCandidate col.val) := by
  unfold candidateScores
  dsimp only
  rw [Nat.zero_div,dot_at rest n col,model_scale]
  exact score_right rest col.val

def candidateWideScores (rest : Algebra Carrier) (n : Nat) : Values Carrier .real [n+2,n+2] :=
  fun i => (model rest).cast (some .fp32) .bf16 .real
    (candidateScores rest (witnessState (n+2)).mem (n+2) 128 0 i)

theorem original_maximum (rest : Algebra Carrier) (n : Nat) :
    (model rest).reduceMax (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (originalScores rest n)
      (rowFor n,(0 : Fin 1),PUnit.unit)=value32 zero32 := by
  have rows :
      (fun j : Fin (n+2) => (originalScores rest n (rowFor n,j,PUnit.unit)).2) =
      (fun j=>scoreOriginal j.val) := by
    funext j
    exact congrArg Prod.snd (score_original_at rest n j)
  have fold := congrArg (fun words : Fin (n+2) → FP.Value .fp32 => value32
    ((List.finRange (n+2)).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (words j)) inf32)) rows
  exact (maximum_row rest (some .fp32) (originalScores rest n) (rowFor n)).trans
    (fold.trans (congrArg value32 (max_left n)))

theorem candidate_maximum (rest : Algebra Carrier) (n : Nat) :
    (model rest).reduceMax (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (candidateWideScores rest n)
      (rowFor n,(0 : Fin 1),PUnit.unit)=value32 zero32 := by
  have words (j : Fin (n+2)) :
      candidateWideScores rest n (rowFor n,j,PUnit.unit)=value32 (scoreCandidate32 j.val) := by
    unfold candidateWideScores
    rw [score_candidate_at rest n j,widen_bf,score_candidate_widens]
  have rows :
      (fun j : Fin (n+2) => (candidateWideScores rest n (rowFor n,j,PUnit.unit)).2) =
      (fun j=>scoreCandidate32 j.val) := by
    funext j
    exact congrArg Prod.snd (words j)
  have fold := congrArg (fun words : Fin (n+2) → FP.Value .fp32 => value32
    ((List.finRange (n+2)).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (words j)) inf32)) rows
  exact (maximum_row rest (some .fp32) (candidateWideScores rest n) (rowFor n)).trans
    (fold.trans (congrArg value32 (max_right n)))

def originalExp (rest : Algebra Carrier) (n : Nat) : Values Carrier .real [n+2,n+2] :=
  let scores := originalScores rest n
  let maxima := (model rest).reduceMax (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true scores
  fun i => (model rest).unary (some .fp32) .exp
    ((model rest).binary (some .fp32) .real .sub (scores i) (maxima (i.1,(0 : Fin 1),PUnit.unit)))

theorem exp_original_at (rest : Algebra Carrier) (n : Nat) (col : Fin (n+2)) :
    originalExp rest n (rowFor n,col,PUnit.unit)=value32 (expOriginal col.val) := by
  unfold originalExp
  dsimp only
  rw [score_original_at rest n col,original_maximum rest n]
  exact exp_left rest col.val

theorem exp_candidate_at (rest : Algebra Carrier) (n : Nat) (col : Fin (n+2)) :
    candidateExp rest (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,col,PUnit.unit)=
      value16 (expCandidate col.val) := by
  unfold candidateExp
  dsimp only
  have top := candidate_maximum rest n
  unfold candidateWideScores at top
  rw [top,narrow_real,narrow_zero,score_candidate_at rest n col]
  exact exp_right rest col.val

theorem original_total_word (rest : Algebra Carrier) (n : Nat) :
    (model rest).reduceSum (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (originalExp rest n)
      (rowFor n,(0 : Fin 1),PUnit.unit)=value32 originalTotal := by
  have lanes :
      (fun j : Fin (n+2) => (originalExp rest n (rowFor n,j,PUnit.unit)).2) =
      (fun j=>expOriginal j.val) := by
    funext j
    exact congrArg Prod.snd (exp_original_at rest n j)
  have fold := congrArg (fun words : Fin (n+2) → FP.Value .fp32 => value32
    ((List.finRange (n+2)).foldl (fun acc j=>FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row rest (some .fp32) (originalExp rest n) (rowFor n)).trans
    (fold.trans (congrArg value32 (sum_left n)))

theorem candidate_total_word (rest : Algebra Carrier) (n : Nat) :
    sumBF (shape:=[n+2,n+2]) 1 Bool.true
      (candidateExp rest (witnessState (n+2)).mem (n+2) 128 0)
      (rowFor n,(0 : Fin 1),PUnit.unit)=value16 candidateTotal := by
  have lanes :
      (fun j : Fin (n+2) => (candidateExp rest (witnessState (n+2)).mem (n+2) 128 0
        (rowFor n,j,PUnit.unit)).1) = (fun j=>expCandidate j.val) := by
    funext j
    exact congrArg Prod.fst (exp_candidate_at rest n j)
  have fold := congrArg (fun words : Fin (n+2) → FP.Value .bf16 => value16
    ((List.finRange (n+2)).foldl (fun acc j=>FP.add .ieeeValue acc (words j)) zero16)) lanes
  exact fold.trans (congrArg value16 (sum_right n))

theorem original_probability (rest : Algebra Carrier) (n : Nat) (col : Fin (n+2)) :
    Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) Bool.false
      (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,col,PUnit.unit)=value16 (pWord Bool.false col.val) := by
  change (model rest).cast none .real .bf16 ((model rest).binary (some .fp32) .real .div
    (originalExp rest n (rowFor n,col,PUnit.unit))
    ((model rest).reduceSum (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (originalExp rest n)
      (rowFor n,(0 : Fin 1),PUnit.unit)))=_
  rw [exp_original_at rest n col,original_total_word rest n,div_real,narrow_real]
  rfl

theorem candidate_probability (rest : Algebra Carrier) (n : Nat) (col : Fin (n+2)) :
    candidateProbabilities rest (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,col,PUnit.unit)=
      value16 (pWord Bool.true col.val) := by
  unfold candidateProbabilities
  dsimp only
  rw [exp_candidate_at rest n col,candidate_total_word rest n,widen_bf,widen_bf,div_real,narrow_real,
    model_cast_same]
  rfl

theorem lane_result (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    resultValues rest candidate (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,(0:Fin 128),PUnit.unit)=
      value16 (result16 candidate) := by
  let a := if candidate then candidateProbabilities rest (witnessState (n+2)).mem (n+2) 128 0
    else Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) Bool.false
      (witnessState (n+2)).mem (n+2) 128 0
  let b := Generic.vValues (witnessState (n+2)).mem (n+2) 128 0
  have left (k : Fin (n+2)) : a (rowFor n,k,PUnit.unit)=value16 (pWord candidate k.val) := by
    cases candidate
    · exact original_probability rest n k
    · exact candidate_probability rest n k
  have words := ordered_words rest a b (rowFor n) (0:Fin 128) (fun j=>pWord candidate j.val)
    (fun j=>sparseV j.val) left (v_at n)
  have word := words.trans (congrArg value32 (output_sum n candidate))
  have cast : (model rest).cast none .fp32 .bf16
      (dotOracle rest a b (rowFor n,(0:Fin 128),PUnit.unit))=value16 (result16 candidate) := by
    rw [show dotOracle rest a b (rowFor n,(0:Fin 128),PUnit.unit)=value32 (result32 candidate) from word,
      narrow_dot,result_narrow]
  cases candidate <;> exact cast

#axiomsClean score_original_at
#axiomsClean score_candidate_at
#axiomsClean original_maximum
#axiomsClean candidate_maximum
#axiomsClean original_probability
#axiomsClean candidate_probability
#axiomsClean lane_result
end
end VeriTile.Triton.FP.BF16AttentionSoftmax

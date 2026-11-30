import bench.bug_detection.tasks.attention__sq16.Proofs.FP.RowWords

namespace VeriTile.Triton.FP.FiniteMaskAttention
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero16 zero32 inf32 ordered_words maximum_row sum_row)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def witnessState (seq : Nat) : State Carrier where
  mem := fun q off =>
    if q="q" then Cell.mk .bf16 (value16 (qWord (off%128)))
    else if q="k" then Cell.mk .bf16 (value16 (kWord (off%128)))
    else if q="v" then Cell.mk .bf16 (value16 (vWord seq off))
    else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def first (n : Nat) : Fin (n+2) := ⟨0,by omega⟩

theorem q_cell (seq off : Nat) :
    ((witnessState seq).mem "q" off).read .bf16=value16 (qWord (off%128)) := by
  simp [witnessState]

theorem k_cell (seq off : Nat) :
    ((witnessState seq).mem "k" off).read .bf16=value16 (kWord (off%128)) := by
  simp [witnessState,show ("k":RegionName)≠"q" by decide]

theorem v_cell (seq off : Nat) :
    ((witnessState seq).mem "v" off).read .bf16=value16 (vWord seq off) := by
  simp [witnessState,show ("v":RegionName)≠"q" by decide,show ("v":RegionName)≠"k" by decide]

theorem qk_first (rest : Algebra Carrier) (n : Nat) (col : Fin (n+2)) :
    dotOracle rest (Generic.qValues (witnessState (n+2)).mem (n+2) 128 0)
      (Generic.kValues (witnessState (n+2)).mem (n+2) 128 0)
      (first n,col,PUnit.unit)=value32 dotWord := by
  let a := Generic.qValues (witnessState (n+2)).mem (n+2) 128 0
  let b := Generic.kValues (witnessState (n+2)).mem (n+2) 128 0
  have left (lane : Fin 128) : a (first n,lane,PUnit.unit)=value16 (qWord lane.val) := by
    unfold a Generic.qValues
    rw [q_cell]
    simp only [first,Fin.val_mk,Nat.zero_mul,Nat.zero_add]
    rw [Nat.mod_eq_of_lt lane.isLt]
  have right (lane : Fin 128) : b (lane,col,PUnit.unit)=value16 (kWord lane.val) := by
    unfold b Generic.kValues
    rw [k_cell]
    simp only [Nat.zero_mul,Nat.zero_add]
    have offset : (col.val*128+lane.val)%128=lane.val := by omega
    rw [offset]
  exact (ordered_words rest a b (first n) col (fun lane=>qWord lane.val) (fun lane=>kWord lane.val) left right).trans
    (congrArg value32 (qk_fold 127))

def actualScores (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :=
  Generic.scores (model rest) (dotOracle rest) (dot_support rest) candidate (witnessState (n+2)).mem (n+2) 128 0

theorem score_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (col : Fin (n+2)) :
    actualScores rest candidate n (first n,col,PUnit.unit)=value32 (scoreWord candidate col.val) := by
  unfold actualScores Generic.scores Generic.dotValues
  simp only [Generic.keyHead,Nat.zero_div]
  rw [qk_first rest n col,selected_scale,score_formula]
  by_cases isFirst : col.val=0
  · have h : ¬ first n < col := by
      change ¬ 0<col.val
      omega
    simp only [scoreWord,if_pos isFirst,if_neg h]
  · have h : first n < col := by
      change 0<col.val
      omega
    simp only [scoreWord,if_neg isFirst,if_pos h]

theorem max_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    (model rest).reduceMax (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (actualScores rest candidate n)
      (first n,(0 : Fin 1),PUnit.unit)=value32 (maxValue candidate) := by
  have lanes :
      (fun j : Fin (n+2)=>(actualScores rest candidate n (first n,j,PUnit.unit)).2) =
      (fun j=>scoreWord candidate j.val) := by
    funext j
    exact congrArg Prod.snd (score_at rest candidate n j)
  have folded := congrArg (fun words : Fin (n+2) → FP.Value .fp32 => value32
    ((List.finRange (n+2)).foldl (fun carry j=>FP.MaximumExact.maximumValue carry (words j)) inf32)) lanes
  exact (maximum_row rest (some .fp32) (actualScores rest candidate n) (first n)).trans
    (folded.trans (congrArg value32 (row_max n candidate)))

def actualExp (rest : Algebra Carrier) (candidate : Bool) (n : Nat) : Values Carrier .real [n+2,n+2] :=
  let scores := actualScores rest candidate n
  let maxes := (model rest).reduceMax (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true scores
  fun i => (model rest).unary (some .fp32) .exp
    ((model rest).binary (some .fp32) .real .sub (scores i) (maxes (i.1,(0 : Fin 1),PUnit.unit)))

theorem exp_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (col : Fin (n+2)) :
    actualExp rest candidate n (first n,col,PUnit.unit)=value32 (expWord candidate col.val) := by
  unfold actualExp
  dsimp only
  rw [score_at rest candidate n col,max_at rest candidate n]
  exact row_first_exp rest candidate col.val

def actualTotal (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :=
  (model rest).reduceSum (some .fp32) (shape:=[n+2,n+2]) 1 Bool.true (actualExp rest candidate n)

theorem total_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (size : KnownSize n) :
    actualTotal rest candidate n (first n,(0 : Fin 1),PUnit.unit)=value32 (totalWord n candidate) := by
  have lanes :
      (fun j : Fin (n+2)=>(actualExp rest candidate n (first n,j,PUnit.unit)).2) =
      (fun j=>expWord candidate j.val) := by
    funext j
    exact congrArg Prod.snd (exp_at rest candidate n j)
  have folded := congrArg (fun words : Fin (n+2) → FP.Value .fp32 => value32
    ((List.finRange (n+2)).foldl (fun acc j=>FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact (sum_row rest (some .fp32) (actualExp rest candidate n) (first n)).trans
    (folded.trans (congrArg value32 (row_exp_sum n size candidate)))

theorem probability_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (size : KnownSize n)
    (col : Fin (n+2)) :
    Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) candidate
      (witnessState (n+2)).mem (n+2) 128 0 (first n,col,PUnit.unit) =
      value16 (probabilityWord n candidate col.val) := by
  change (model rest).cast none .real .bf16 ((model rest).binary (some .fp32) .real .div
    (actualExp rest candidate n (first n,col,PUnit.unit))
    (actualTotal rest candidate n (first n,(0 : Fin 1),PUnit.unit)))=_
  rw [exp_at rest candidate n col,total_at rest candidate n size,div_word,cast_to_bf]
  rfl

#axiomsClean qk_first
#axiomsClean score_at
#axiomsClean max_at
#axiomsClean total_at
#axiomsClean probability_at
end
end VeriTile.Triton.FP.FiniteMaskAttention

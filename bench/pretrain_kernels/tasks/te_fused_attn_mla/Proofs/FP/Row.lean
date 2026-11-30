import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Softmax
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 11600000

def rowWord (candidate : Bool) (key : Nat) : FP.Value .fp32 :=
  if candidate then maskedWord key else positive32
def rowPeak (candidate : Bool) : FP.Value .fp32 := if candidate then score32 else positive32
def expWord (candidate : Bool) (key : Nat) : FP.Value .fp32 :=
  if candidate then indicator key else nan32
def totalWord (candidate : Bool) : FP.Value .fp32 := if candidate then one32 else nan32
def probability (candidate : Bool) (key : Nat) : FP.Value .fp32 :=
  FP.div .ieeeValue (expWord candidate key) (totalWord candidate)

theorem probability_old (key : Nat) : probability Bool.false key=nan32 := div_nan nan32
theorem probability_new (key : Nat) : probability Bool.true key=indicator key := by
  by_cases k : key=0
  · simp only [probability,expWord,totalWord,if_true,indicator,k,one_div_one]
  · simp only [probability,expWord,totalWord,if_true,indicator,k,if_false,zero_div_one]

theorem exp_selected (rest : Algebra Carrier) (candidate : Bool) (k : Nat) :
    (selected rest).unary (some .fp32) .exp
      ((selected rest).binary (some .fp32) .real .sub
        (value32 (rowWord candidate k)) (value32 (rowPeak candidate))) =
      value32 (expWord candidate k) := by
  change (selected rest).unary (some .fp32) .exp
    (value32 (FP.sub .ieeeValue (rowWord candidate k) (rowPeak candidate)))=_
  cases candidate
  · change (selected rest).unary (some .fp32) .exp (value32 (FP.sub .ieeeValue positive32 positive32))=value32 nan32
    rw [old_softmax_words.2.2.1,exp_nan_selected]
  · exact shifted_exponential rest k

def exponentRows {n : Nat} (M : Algebra Carrier) (scores : Values Carrier .real [n,128]) :
    Values Carrier .real [n,128] :=
  fun i => M.unary (some .fp32) .exp (M.binary (some .fp32) .real .sub (scores i)
    (M.reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.true scores (i.1,0,PUnit.unit)))

theorem row_maximum {n : Nat} (candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (rowWord candidate k.val)) :
    ∀ keep : Bool, (selected rest).reduceMax (some .fp32) (shape:=[n,128]) 1 keep scores
      (match keep with | Bool.false => (i,PUnit.unit) | Bool.true => (i,(0 : Fin 1),PUnit.unit)) =
      value32 (rowPeak candidate) := by
  intro keep
  have agreed : value32 ((List.finRange 128).foldl
      (fun acc j=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2) inf32)=
      value32 (rowPeak candidate) := by
    have sameStep : (fun acc (j : Fin 128)=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2)=
        (fun acc j=>FP.MaximumExact.maximumValue acc (rowWord candidate j.val)) := by
      funext acc j
      rw [words j]
      rfl
    rw [sameStep]
    cases candidate
    · exact congrArg value32 old_row_maximum
    · exact congrArg value32 new_row_maximum
  cases keep <;> exact agreed

theorem row_denominator {n : Nat} (candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (rowWord candidate k.val)) :
    (selected rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (exponentRows (selected rest) scores)
      (i,PUnit.unit)=value32 (totalWord candidate) := by
  change value32 ((List.finRange 128).foldl (fun acc j=>FP.add .ieeeValue acc
    ((exponentRows (selected rest) scores (i,j,PUnit.unit)).2)) zero32)=_
  have entry (j : Fin 128) :
      (exponentRows (selected rest) scores (i,j,PUnit.unit)).2=expWord candidate j.val := by
    unfold exponentRows
    dsimp only
    rw [words j,row_maximum candidate rest scores i words Bool.true,exp_selected]
    rfl
  have sameStep : (fun acc (j : Fin 128)=>FP.add .ieeeValue acc ((exponentRows (selected rest) scores (i,j,PUnit.unit)).2))=
      (fun acc j=>FP.add .ieeeValue acc (expWord candidate j.val)) := by
    funext acc j
    rw [entry j]
  rw [sameStep]
  cases candidate
  · exact congrArg value32 old_row_total
  · exact congrArg value32 new_row_total

theorem softmax_tile_in_first_row (j k : Fin 128) : softmaxTileAddress j.val k.val=k.val := by
  have hj:=j.isLt
  have hk:=k.isLt
  unfold softmaxTileAddress
  omega

theorem softmax_query_in_first_row (j : Fin 128) : softmaxQueryAddress j.val=j.val := by
  have hj:=j.isLt
  unfold softmaxQueryAddress
  omega

attribute [local irreducible] softmaxRun selected
theorem softmaxRaw_first_row (candidate : Bool) (rest : Algebra Carrier) (inputRegion outputRegion : RegionName)
    (n : Nat) (s : State Carrier) (out : Fin n) (below : out.val < 128)
    (words : ∀ k : Fin 128, (s.mem inputRegion k.val).read .real=value32 (rowWord candidate k.val)) :
    softmaxRaw inputRegion n (selected rest) s out=value32 (probability candidate out.val) := by
  let j : Fin 128 := ⟨out.val,below⟩
  let rows := softmaxRows inputRegion n s
  have row (k : Fin 128) : rows (out,k,PUnit.unit)=value32 (rowWord candidate k.val) := by
    change (s.mem inputRegion (softmaxTileAddress j.val k.val)).read .real=_
    rw [softmax_tile_in_first_row]
    exact words k
  have own : (s.mem inputRegion (softmaxQueryAddress out.val)).read .real=value32 (rowWord candidate out.val) := by
    change (s.mem inputRegion (softmaxQueryAddress j.val)).read .real=_
    rw [softmax_query_in_first_row]
    exact words j
  unfold softmaxRaw
  change (selected rest).cast (some .fp32) .real .real ((selected rest).binary (some .fp32) .real .div
    ((selected rest).unary (some .fp32) .exp ((selected rest).binary (some .fp32) .real .sub
      ((s.mem inputRegion (softmaxQueryAddress out.val)).read .real)
      ((selected rest).reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.false rows (out,PUnit.unit))))
    ((selected rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (exponentRows (selected rest) rows)
      (out,PUnit.unit))) = _
  rw [own,row_maximum candidate rest rows out row Bool.false,row_denominator candidate rest rows out row,exp_selected]
  unfold selected
  rfl

theorem softmax_first_row (candidate : Bool) (rest : Algebra Carrier) (inputRegion outputRegion : RegionName)
    (n : Nat) (s : State Carrier) (out : Fin n) (below : out.val < 128)
    (words : ∀ k : Fin 128, (s.mem inputRegion k.val).read .real=value32 (rowWord candidate k.val)) :
    (softmaxRun inputRegion outputRegion n (selected rest) s).val.mem outputRegion out.val =
      Cell.mk .real (value32 (probability candidate out.val)) := by
  have loads : (selected rest).fp32Load=id := by unfold selected; rfl
  exact (softmax_cell inputRegion outputRegion n (selected rest) loads s out).trans
    (congrArg (Cell.mk .real) (softmaxRaw_first_row candidate rest inputRegion outputRegion n s out below words))

#axiomsClean softmaxRaw_first_row
#axiomsClean softmax_first_row
end
end VeriTile.Triton.FP.TEMlaPair.Forward

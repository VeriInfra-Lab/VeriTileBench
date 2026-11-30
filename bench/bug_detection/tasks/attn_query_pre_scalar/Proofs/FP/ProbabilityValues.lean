import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.WitnessValues

namespace VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def actualScores (rest : Algebra Carrier) (useCandidateScale : Bool) :=
  Generic.scores (profile rest) (dotOracle rest) (dot_support rest) useCandidateScale witnessState.mem 16 128 0

theorem maximum_at (rest : Algebra Carrier) (useCandidateScale : Bool) :
    (profile rest).reduceMax (some .fp32) (shape:=[16,16]) 1 Bool.true (actualScores rest useCandidateScale)
      ((1 : Fin 16),(0 : Fin 1),PUnit.unit)=value32 (scaleWord useCandidateScale) := by
  have lanes : (fun k : Fin 16=>(actualScores rest useCandidateScale ((1 : Fin 16),k,PUnit.unit)).2)=
      (fun k=>scoreWord useCandidateScale k) := by
    funext k
    exact congrArg Prod.snd (scores_at rest useCandidateScale k)
  have folded:=congrArg (fun f : Fin 16 → FP.Value .fp32=>value32
    ((List.finRange 16).foldl (fun acc k=>FP.MaximumExact.maximumValue acc (f k)) inf32)) lanes
  exact (maximum_row rest (some .fp32) (actualScores rest useCandidateScale) (1 : Fin 16)).trans
    (folded.trans (congrArg value32 (maximum_score useCandidateScale)))

def actualExp (rest : Algebra Carrier) (useCandidateScale : Bool) : Values Carrier .real [16,16] :=
  let s:=actualScores rest useCandidateScale
  let maximum:=(profile rest).reduceMax (some .fp32) (shape:=[16,16]) 1 Bool.true s
  fun i=>(profile rest).unary (some .fp32) .exp
    ((profile rest).binary (some .fp32) .real .sub (s i) (maximum (i.1,(0 : Fin 1),PUnit.unit)))

theorem difference_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile rest).binary (some .fp32) .real .sub (value32 a) (value32 b) =
      value32 (FP.sub .ieeeValue a b) := by
  simp only [profile,show Binary.sub ≠ Binary.pow by decide,false_and,if_false,
    VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.sub_value,value32_second]

theorem exp_at (rest : Algebra Carrier) (useCandidateScale : Bool) (j : Fin 16) :
    actualExp rest useCandidateScale ((1 : Fin 16),j,PUnit.unit)=value32 (weightExp useCandidateScale j) := by
  have selected := scores_at rest useCandidateScale j
  have maximum := maximum_at rest useCandidateScale
  let M := profile rest
  have difference := congrArg₂ (M.binary (some .fp32) .real .sub) selected maximum
  have scalar := (difference_word rest (scoreWord useCandidateScale j) (scaleWord useCandidateScale)).trans
    (congrArg value32 (stabilize_words useCandidateScale j))
  exact (congrArg (M.unary (some .fp32) .exp) (difference.trans scalar)).trans (exp_at_word rest useCandidateScale j)

def actualTotal (rest : Algebra Carrier) (useCandidateScale : Bool) :=
  (profile rest).reduceSum (some .fp32) (shape:=[16,16]) 1 Bool.true (actualExp rest useCandidateScale)

theorem total_at (rest : Algebra Carrier) (useCandidateScale : Bool) :
    actualTotal rest useCandidateScale ((1 : Fin 16),(0 : Fin 1),PUnit.unit)=value32 (totalWord useCandidateScale) := by
  have lanes : (fun k : Fin 16=>(actualExp rest useCandidateScale ((1 : Fin 16),k,PUnit.unit)).2)=
      (fun k=>weightExp useCandidateScale k) := by
    funext k
    exact congrArg Prod.snd (exp_at rest useCandidateScale k)
  have folded:=congrArg (fun f : Fin 16 → FP.Value .fp32=>value32
    ((List.finRange 16).foldl (fun acc k=>FP.add .ieeeValue acc (f k)) zero32)) lanes
  exact (sum_row rest (some .fp32) (actualExp rest useCandidateScale) (1 : Fin 16)).trans
    (folded.trans (congrArg value32 (exp_total useCandidateScale)))

theorem probability_arithmetic (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile rest).cast none .real .bf16
      ((profile rest).binary (some .fp32) .real .div (value32 a) (value32 b)) =
      value16 (FP.cast .bf16 .ieeeValue (FP.div .ieeeValue a b)) := by
  change (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).cast none .real .bf16
    ((profile rest).binary (some .fp32) .real .div (value32 a) (value32 b)) = _
  simp only [profile,show Binary.div ≠ Binary.pow by decide,false_and,if_false,
    VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.div_value,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.cast_narrow,value32_second]

theorem probability_at (rest : Algebra Carrier) (useCandidateScale : Bool) (j : Fin 16) :
    Generic.probabilities (profile rest) (dotOracle rest) (dot_support rest) useCandidateScale witnessState.mem 16 128 0
      ((1 : Fin 16),j,PUnit.unit)=value16 (pWord useCandidateScale j) := by
  change (profile rest).cast none .real .bf16 ((profile rest).binary (some .fp32) .real .div
    (actualExp rest useCandidateScale ((1 : Fin 16),j,PUnit.unit))
    (actualTotal rest useCandidateScale ((1 : Fin 16),(0 : Fin 1),PUnit.unit)))=value16 (pWord useCandidateScale j)
  have divided:=congrArg₂ ((profile rest).binary (some .fp32) .real .div) (exp_at rest useCandidateScale j) (total_at rest useCandidateScale)
  have cast:=congrArg ((profile rest).cast none .real .bf16) divided
  exact cast.trans (probability_arithmetic rest (weightExp useCandidateScale j) (totalWord useCandidateScale))

theorem output_value (rest : Algebra Carrier) (useCandidateScale : Bool) :
    Generic.resultValues (profile rest) (dotOracle rest) (dot_support rest) useCandidateScale witnessState.mem 16 128 0
      ((1 : Fin 16),(0 : Fin 128),PUnit.unit)=value16 (resultWord useCandidateScale) := by
  let a:=Generic.probabilities (profile rest) (dotOracle rest) (dot_support rest) useCandidateScale witnessState.mem 16 128 0
  let b:=Generic.vValues witnessState.mem 16 128 0
  have left : ∀ k : Fin 16, a ((1 : Fin 16),k,PUnit.unit)=value16 (pWord useCandidateScale k) := probability_at rest useCandidateScale
  have right : ∀ k : Fin 16, b (k,(0 : Fin 128),PUnit.unit)=value16 (valueWord k) := by
    intro k
    simpa only [b,Generic.vValues,Nat.zero_mul,Nat.zero_add] using v_word k (0 : Fin 128)
  have graph := ordered_words rest a b (1 : Fin 16) (0 : Fin 128) (pWord useCandidateScale) valueWord left right
  have cast := congrArg ((profile rest).cast none .fp32 .bf16) graph
  have narrow (x : FP.Value .fp32) : (profile rest).cast none .fp32 .bf16 (value32 x) =
      value16 (FP.cast .bf16 .ieeeValue x) := rfl
  exact cast.trans ((narrow _).trans (congrArg value16 (result_bits useCandidateScale)))

#axiomsClean maximum_at
#axiomsClean exp_at
#axiomsClean total_at
#axiomsClean probability_at
#axiomsClean output_value
end
end VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph

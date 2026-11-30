import bench.bug_detection.tasks.attn_softcap_missing.Proofs.FP.Concrete
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows
namespace VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def actualScores (rest : Algebra Carrier) (fill : Bool) :=
  Generic.scores (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0

theorem maximum_zero (rest : Algebra Carrier) (fill : Bool) :
    (model rest).reduceMax (some .fp32) (shape:=[64,64]) 1 Bool.true (actualScores rest fill)
      ((0 : Fin 64),(0 : Fin 1),PUnit.unit)=value32 (maximumWord fill) := by
  have lanes : (fun k : Fin 64=>(actualScores rest fill ((0 : Fin 64),k,PUnit.unit)).2)=
      (fun k=>scoreWord fill k) := by
    funext k
    exact congrArg Prod.snd (scores_zero rest fill k)
  have folded:=congrArg (fun f : Fin 64 → FP.Value .fp32=>value32
    ((List.finRange 64).foldl (fun acc k=>FP.MaximumExact.maximumValue acc (f k)) inf32)) lanes
  exact (maximum_row rest (some .fp32) (actualScores rest fill) (0 : Fin 64)).trans
    (folded.trans (congrArg value32 (scores_max fill)))
#axiomsClean maximum_zero

def actualExp (rest : Algebra Carrier) (fill : Bool) : Values Carrier .real [64,64] :=
  let s:=actualScores rest fill
  let maximum:=(model rest).reduceMax (some .fp32) (shape:=[64,64]) 1 Bool.true s
  fun i=>(model rest).unary (some .fp32) .exp
    ((model rest).binary (some .fp32) .real .sub (s i) (maximum (i.1,(0 : Fin 1),PUnit.unit)))

theorem exp_at (rest : Algebra Carrier) (fill : Bool) (j : Fin 64) :
    actualExp rest fill ((0 : Fin 64),j,PUnit.unit)=value32 (eWord fill j) := by
  have selected := scores_zero rest fill j
  have maximum := maximum_zero rest fill
  have difference := congrArg₂ ((model rest).binary (some .fp32) .real .sub) selected maximum
  have exponential := congrArg ((model rest).unary (some .fp32) .exp) difference
  have scalar : (model rest).unary (some .fp32) .exp
      ((model rest).binary (some .fp32) .real .sub (value32 (scoreWord fill j)) (value32 (maximumWord fill)))=
      value32 (eWord fill j) := by
    change value32 (FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue (scoreWord fill j) (maximumWord fill)))=_
    exact congrArg value32 (exponent_at rest fill j)
  exact exponential.trans scalar
#axiomsClean exp_at

def actualTotal (rest : Algebra Carrier) (fill : Bool) :=
  (model rest).reduceSum (some .fp32) (shape:=[64,64]) 1 Bool.true (actualExp rest fill)

theorem total_at (rest : Algebra Carrier) (fill : Bool) :
    actualTotal rest fill ((0 : Fin 64),(0 : Fin 1),PUnit.unit)=value32 (totalWord fill) := by
  have lanes : (fun k : Fin 64=>(actualExp rest fill ((0 : Fin 64),k,PUnit.unit)).2)=
      (fun k=>eWord fill k) := by
    funext k
    exact congrArg Prod.snd (exp_at rest fill k)
  have folded:=congrArg (fun f : Fin 64 → FP.Value .fp32=>value32
    ((List.finRange 64).foldl (fun acc k=>FP.add .ieeeValue acc (f k)) zero32)) lanes
  exact (sum_row rest (some .fp32) (actualExp rest fill) (0 : Fin 64)).trans
    (folded.trans (congrArg value32 (exponent_sum fill)))
#axiomsClean total_at

theorem probability_at (rest : Algebra Carrier) (fill : Bool) (j : Fin 64) :
    Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
      ((0 : Fin 64),j,PUnit.unit)=value16 (pWord fill j) := by
  change (model rest).cast none .real .bf16 ((model rest).binary (some .fp32) .real .div
    (actualExp rest fill ((0 : Fin 64),j,PUnit.unit))
    (actualTotal rest fill ((0 : Fin 64),(0 : Fin 1),PUnit.unit)))=value16 (pWord fill j)
  have divided:=congrArg₂ ((model rest).binary (some .fp32) .real .div) (exp_at rest fill j) (total_at rest fill)
  have cast:=congrArg ((model rest).cast none .real .bf16) divided
  have scalar : (model rest).cast none .real .bf16 ((model rest).binary (some .fp32) .real .div
      (value32 (eWord fill j)) (value32 (totalWord fill)))=value16 (pWord fill j) := by
    change value16 (FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (eWord fill j) (totalWord fill)))=_
    exact congrArg value16 (divide_at fill j)
  exact cast.trans scalar
#axiomsClean probability_at

theorem output_value (rest : Algebra Carrier) (fill : Bool) :
    Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
      ((0 : Fin 64),(0 : Fin 128),PUnit.unit)=value16 (resultWord16 fill) := by
  let a:=Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
  let b:=Generic.vValues witnessState.mem 64 128 0
  have left : ∀ k : Fin 64, a ((0 : Fin 64),k,PUnit.unit)=value16 (pWord fill k) := probability_at rest fill
  have right : ∀ k : Fin 64, b (k,(0 : Fin 128),PUnit.unit)=value16 (vWord k) := by
    intro k
    simpa only [b,Generic.vValues,Nat.zero_mul,Nat.zero_add] using value_at k (0 : Fin 128)
  have graph:=ordered_words rest a b (0 : Fin 64) (0 : Fin 128) (pWord fill) vWord left right
  have complete:=graph.trans (congrArg value32 (final_dot fill))
  have cast:=(congrArg ((model rest).cast none .fp32 .bf16) complete)
  have narrowed : (model rest).cast none .fp32 .bf16 (value32 (resultWord32 fill))=
      value16 (resultWord16 fill) := by
    exact (cast_dot rest none (value32 (resultWord32 fill))).trans (congrArg value16 (narrow_result fill))
  exact cast.trans narrowed
#axiomsClean maximum_zero
#axiomsClean exp_at
#axiomsClean total_at
#axiomsClean probability_at
#axiomsClean output_value
end
end VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph

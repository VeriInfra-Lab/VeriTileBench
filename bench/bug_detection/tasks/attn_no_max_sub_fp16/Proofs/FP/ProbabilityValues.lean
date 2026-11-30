import bench.bug_detection.tasks.attn_no_max_sub_fp16.Proofs.FP.Concrete
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def actualScores (rest : Algebra Carrier) (fill : Bool) : Values Carrier .real [64,64] :=
  Generic.scores (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0

def originalMaximum (rest : Algebra Carrier) :=
  (model rest).reduceMax (some .fp32) (shape := [64,64]) 1 Bool.true (actualScores rest Bool.false)

theorem maximum_at (rest : Algebra Carrier) :
    originalMaximum rest ((0 : Fin 64),(0 : Fin 1),PUnit.unit) = value32 largeScore := by
  have lanes : (fun k : Fin 64 => (actualScores rest Bool.false ((0 : Fin 64),k,PUnit.unit)).2) =
      (fun k => scoreWord k) := by
    funext k
    exact congrArg Prod.snd (scores_at rest Bool.false k)
  have folded := congrArg (fun f : Fin 64 → FP.Value .fp32 => value32
    ((List.finRange 64).foldl (fun acc k => FP.MaximumExact.maximumValue acc (f k)) inf32)) lanes
  exact (maximum_row rest (some .fp32) (actualScores rest Bool.false) (0 : Fin 64)).trans
    (folded.trans (congrArg value32 scores_max))

def originalExp (rest : Algebra Carrier) : Values Carrier .real [64,64] :=
  fun i => (model rest).unary (some .fp32) .exp
    ((model rest).binary (some .fp32) .real .sub (actualScores rest Bool.false i)
      (originalMaximum rest (i.1,(0 : Fin 1),PUnit.unit)))

theorem exp_at (rest : Algebra Carrier) (j : Fin 64) :
    originalExp rest ((0 : Fin 64),j,PUnit.unit) = value32 (eWord j) := by
  have difference := congrArg₂ ((model rest).binary (some .fp32) .real .sub)
    (scores_at rest Bool.false j) (maximum_at rest)
  have exponential := congrArg ((model rest).unary (some .fp32) .exp) difference
  have scalar : (model rest).unary (some .fp32) .exp
      ((model rest).binary (some .fp32) .real .sub (value32 (scoreWord j)) (value32 largeScore)) =
      value32 (eWord j) :=
    congrArg value32 (exponent_at rest j)
  exact exponential.trans scalar

def originalTotal (rest : Algebra Carrier) :=
  (model rest).reduceSum (some .fp32) (shape := [64,64]) 1 Bool.true (originalExp rest)

theorem total_at (rest : Algebra Carrier) :
    originalTotal rest ((0 : Fin 64),(0 : Fin 1),PUnit.unit) = value32 one32 := by
  have lanes : (fun k : Fin 64 => (originalExp rest ((0 : Fin 64),k,PUnit.unit)).2) =
      (fun k => eWord k) := by
    funext k
    exact congrArg Prod.snd (exp_at rest k)
  have folded := congrArg (fun f : Fin 64 → FP.Value .fp32 => value32
    ((List.finRange 64).foldl (fun acc k => FP.add .ieeeValue acc (f k)) zero32)) lanes
  exact (sum_row rest (some .fp32) (originalExp rest) (0 : Fin 64)).trans
    (folded.trans (congrArg value32 exponent_sum))

def candidateExp (rest : Algebra Carrier) : Values Carrier .fp16 [64,64] :=
  Generic.halfExp (model rest) (actualScores rest Bool.true)

theorem candidate_exp_at (rest : Algebra Carrier) (j : Fin 64) :
    candidateExp rest ((0 : Fin 64),j,PUnit.unit) = value32 (eHalfWord j) := by
  let M := model rest
  let exp := fun x => M.cast none .real .fp16
    (M.unary (some .fp32) .exp (M.cast (some .fp32) .fp16 .real (M.cast none .real .fp16 x)))
  have actual := congrArg exp (scores_at rest Bool.true j)
  exact actual.trans (congrArg value32 (half_exp_at rest j))

def candidateTotal (rest : Algebra Carrier) :=
  halfSum (shape := [64,64]) 1 Bool.true (candidateExp rest)

theorem candidate_total_at (rest : Algebra Carrier) :
    candidateTotal rest ((0 : Fin 64),(0 : Fin 1),PUnit.unit) = value32 plusInf32 := by
  have lanes : (fun k : Fin 64 => (candidateExp rest ((0 : Fin 64),k,PUnit.unit)).2) =
      (fun k => eHalfWord k) := by
    funext k
    exact congrArg Prod.snd (candidate_exp_at rest k)
  have folded := congrArg (fun f : Fin 64 → FP.Value .fp32 => value32
    ((List.finRange 64).foldl (fun acc k => addHalf acc (f k)) zero32)) lanes
  exact folded.trans (congrArg value32 exponent_half_sum)

theorem probability_at (rest : Algebra Carrier) (fill : Bool) (j : Fin 64) :
    Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
      ((0 : Fin 64),j,PUnit.unit) = value16 (pWord fill j) := by
  let M := model rest
  cases fill
  · let ratio := fun x den => M.cast none .real .bf16 (M.binary (some .fp32) .real .div x den)
    have formula := congrArg₂ ratio (exp_at rest j) (total_at rest)
    exact formula
  · let ratio := fun x den => M.cast none .fp16 .bf16 (M.cast none .real .fp16
      (M.binary (some .fp32) .real .div (M.cast (some .fp32) .fp16 .real x)
        (M.cast (some .fp32) .fp16 .real den)))
    have formula := congrArg₂ ratio (candidate_exp_at rest j) (candidate_total_at rest)
    exact formula

theorem output_value (rest : Algebra Carrier) (fill : Bool) :
    Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
      ((0 : Fin 64),(0 : Fin 128),PUnit.unit) = value16 (resultWord16 fill) := by
  let a := Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) fill witnessState.mem 64 128 0
  let b := Generic.vValues witnessState.mem 64 128 0
  have left : ∀ k : Fin 64, a ((0 : Fin 64),k,PUnit.unit) = value16 (pWord fill k) := probability_at rest fill
  have right : ∀ k : Fin 64, b (k,(0 : Fin 128),PUnit.unit) = value16 (vWord k) := by
    intro k
    simpa only [b,Generic.vValues,Nat.zero_mul,Nat.zero_add] using value_at k (0 : Fin 128)
  have graph := ordered_words rest a b (0 : Fin 64) (0 : Fin 128) (pWord fill) vWord left right
  have complete := graph.trans (congrArg value32 (final_dot fill))
  have cast := congrArg ((model rest).cast none .fp32 .bf16) complete
  have narrowed := (cast_dot rest none (value32 (resultWord32 fill))).trans
    (congrArg value16 (narrow_result fill))
  exact cast.trans narrowed

#axiomsClean maximum_at
#axiomsClean exp_at
#axiomsClean total_at
#axiomsClean candidate_exp_at
#axiomsClean candidate_total_at
#axiomsClean probability_at
#axiomsClean output_value
end
end VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph

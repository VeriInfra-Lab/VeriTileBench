import bench.bug_detection.tasks.attention__sq16.Proofs.FP.RowScores
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.ReadFirst
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.FullSafety

namespace VeriTile.Triton.FP.FiniteMaskAttention
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 ordered_words)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

def firstLane : Fin 128 := 0

theorem v_word_first (n : Nat) (j : Fin (n+2)) :
    Generic.vValues (witnessState (n+2)).mem (n+2) 128 0 (j,firstLane,PUnit.unit) =
      value16 (valueWord j.val) := by
  unfold Generic.vValues
  rw [v_cell]
  have inside : j.val*128 < (n+2)*128 := Nat.mul_lt_mul_of_pos_right j.isLt (by decide)
  have divisor : j.val*128 % ((n+2)*128) = j.val*128 := Nat.mod_eq_of_lt inside
  simp only [firstLane,Fin.val_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero,vWord,divisor,
    Nat.mul_eq_zero,show (128:Nat)≠0 by decide,or_false,valueWord]

theorem first_output_value (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (size : KnownSize n) :
    Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) candidate
      (witnessState (n+2)).mem (n+2) 128 0 (first n,firstLane,PUnit.unit) =
      value16 (outWord16 candidate) := by
  let a := Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) candidate
    (witnessState (n+2)).mem (n+2) 128 0
  let b := Generic.vValues (witnessState (n+2)).mem (n+2) 128 0
  have dot := ordered_words rest a b (first n) firstLane
    (fun j=>probabilityWord n candidate j.val) (fun j=>valueWord j.val)
    (probability_at rest candidate n size) (v_word_first n)
  have sum := dot.trans (congrArg value32 (row_dot n size candidate))
  change (model rest).cast none .fp32 .bf16 (dotOracle rest a b (first n,firstLane,PUnit.unit)) = _
  rw [show dotOracle rest a b (first n,firstLane,PUnit.unit)=value32 (outWord32 candidate) from sum,
    cast_dot_bf,narrow_output]

def fixedSource (n : Nat) (candidate : Bool) := Generic.source candidate 16 (n+2) 128

def execution (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    {o : State Carrier // run (model rest) (fixedSource n candidate).surfaceBody (witnessState (n+2))=some o} :=
  Generic.execution (model rest) (dotOracle rest) (dot_support rest) candidate 16 (n+2) 128
    (by omega) (witnessState (n+2))

theorem output_cell (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (size : KnownSize n) :
    (execution rest candidate n).val.mem "out" 0 =
      Cell.mk .bf16 (value16 (outWord16 candidate)) := by
  have read := Generic.execution_first (model rest) (dotOracle rest) (dot_support rest)
    candidate 15 (n+2) 128 (by omega) (by decide) (witnessState (n+2))
  exact read.trans (congrArg (Cell.mk .bf16) (first_output_value rest candidate n size))

theorem witness_outputs (rest : Algebra Carrier) (n : Nat) (size : KnownSize n) :
    ∃ left right,
      runSchedule [{kernel := fixedSource n Bool.false,backend := model rest,pids := fun _ => 0}]
        (witnessState (n+2)) = some left ∧
      runSchedule [{kernel := fixedSource n Bool.true,backend := model rest,pids := fun _ => 0}]
        (witnessState (n+2)) = some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (outWord16 Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (outWord16 Bool.true)) := by
  refine ⟨(execution rest Bool.false n).val,(execution rest Bool.true n).val,?_,?_,
    output_cell rest Bool.false n size,output_cell rest Bool.true n size⟩
  · rw [runSchedule_singleton]
    exact (execution rest Bool.false n).property
  · rw [runSchedule_singleton]
    exact (execution rest Bool.true n).property

#axiomsClean v_word_first
#axiomsClean first_output_value
#axiomsClean witness_outputs
end
end VeriTile.Triton.FP.FiniteMaskAttention

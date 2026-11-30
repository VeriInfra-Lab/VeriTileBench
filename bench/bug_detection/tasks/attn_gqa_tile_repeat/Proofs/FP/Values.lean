import bench.bug_detection.tasks.attn_gqa_tile_repeat.Proofs.FP.Formula
import bench.bug_detection.tasks.attn_gqa_tile_repeat.Proofs.FP.HeadOne
namespace VeriTile.Bench.BugDetection.attn_gqa_tile_repeat.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

def dotOracle (rest : Algebra Carrier) : Generic.DotOracle := VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.dotOracle rest
theorem dot_support (rest : Algebra Carrier) : Generic.DotSupport (model rest) (dotOracle rest) :=
  VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.dot_support rest

/-- Only the first value row of KV head zero contains ones. -/
def vPayload (offset : Nat) : FP.Value .bf16 := if offset < 128 then one16 else zero16

def witnessState : State Carrier where
  mem := fun region offset =>
    Cell.mk .bf16 (value16 (if region = "v" then vPayload offset else zero16))
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun dtype _ _ => defaultValue dtype

def preState (rest : Algebra Carrier) (candidate : Bool) : State Carrier :=
  (Generic.before_head_one (model rest) (dotOracle rest) (dot_support rest) candidate 16 16 128 (by decide) witnessState).val

theorem pre_inputs (rest : Algebra Carrier) (candidate : Bool) (region : RegionName) (different : region ≠ "out") :
    (preState rest candidate).mem region = witnessState.mem region :=
  Generic.before_head_one_input (model rest) (dotOracle rest) (dot_support rest) candidate 16 16 128 (by decide) witnessState region different

theorem probability_row_zero (rest : Algebra Carrier) (candidate : Bool) (col : Fin 16) :
    Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) candidate
      (preState rest candidate).mem 16 128 1 ((0 : Fin 16),col,PUnit.unit) =
      value16 (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.pWord Bool.false col) := by
  have queries : Generic.qValues (preState rest candidate).mem 16 128 1 =
      VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.qValues VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem 16 128 0 := by
    funext i
    simp [Generic.qValues, VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.qValues,
      pre_inputs rest candidate "q" (by decide), witnessState, VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState, Cell.read_same]
  have keys : Generic.kValues (preState rest candidate).mem 16 128 (Generic.keyHead candidate 1) =
      VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.kValues VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem 16 128 0 := by
    funext i
    simp [Generic.kValues, VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.kValues,
      pre_inputs rest candidate "k" (by decide), witnessState, VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState, Cell.read_same]
  exact (congrFun (Generic.probabilities_from_causal (model rest) (dotOracle rest) (dot_support rest)
    candidate (preState rest candidate).mem VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem 16 128 1 queries keys)
    ((0 : Fin 16),col,PUnit.unit)).trans (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.probability_at rest Bool.false col)

def selectedV (candidate : Bool) (row : Fin 16) : FP.Value .bf16 :=
  if candidate then zero16 else VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.vWord row

theorem value_col_zero (rest : Algebra Carrier) (candidate : Bool) (row : Fin 16) :
    Generic.vValues (preState rest candidate).mem 16 128 (Generic.keyHead candidate 1)
      (row,(0 : Fin 128),PUnit.unit) = value16 (selectedV candidate row) := by
  unfold Generic.vValues
  rw [pre_inputs rest candidate "v" (by decide)]
  cases candidate
  · have rowZero : row.val * 128 < 128 ↔ row.val = 0 := by omega
    simp [Generic.keyHead, witnessState, vPayload, selectedV, VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.vWord,
      Cell.read_same, rowZero]
  · have outside : ¬((16 + row.val) * 128 < 128) := by omega
    simp [Generic.keyHead, witnessState, vPayload, selectedV, Cell.read_same, outside]

theorem zero_values_dot :
    wordDot 16 (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.pWord Bool.false) (fun _ => zero16) = zero32 := by
  have product (row : Fin 16) : FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.pWord Bool.false row))
      (FP.cast .fp32 .ieeeValue zero16) = zero32 := by
    by_cases first : row.val = 0
    · simpa [VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.pWord, VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.limit,
        VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.resultWord16, first, widen_one, widen_zero] using
        VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.one_mul_zero
    · simp [VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.pWord, VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.limit,
        first, widen_zero, product_zero]
  simp only [wordDot, product]
  apply fold_fixed
  intro i member
  exact zero_add_zero

def expectedWord32 (candidate : Bool) : FP.Value .fp32 := if candidate then zero32 else one32
def expectedWord16 (candidate : Bool) : FP.Value .bf16 := if candidate then zero16 else one16

theorem selected_dot (candidate : Bool) :
    wordDot 16 (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.pWord Bool.false) (selectedV candidate) = expectedWord32 candidate := by
  cases candidate
  · exact VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.final_dot Bool.false
  · exact zero_values_dot

theorem output_value (rest : Algebra Carrier) (candidate : Bool) :
    Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) candidate
      (preState rest candidate).mem 16 128 1 ((0 : Fin 16),(0 : Fin 128),PUnit.unit) =
      value16 (expectedWord16 candidate) := by
  let a := Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) candidate
    (preState rest candidate).mem 16 128 1
  let b := Generic.vValues (preState rest candidate).mem 16 128 (Generic.keyHead candidate 1)
  have values := ordered_words rest a b (0 : Fin 16) (0 : Fin 128)
    (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.pWord Bool.false) (selectedV candidate)
    (probability_row_zero rest candidate) (value_col_zero rest candidate)
  have observed := values.trans (congrArg value32 (selected_dot candidate))
  have cast := congrArg ((model rest).cast none .fp32 .bf16) observed
  have scalar : (model rest).cast none .fp32 .bf16 (value32 (expectedWord32 candidate)) =
      value16 (expectedWord16 candidate) := by
    cases candidate <;> simp only [expectedWord32,expectedWord16,Bool.false_eq_true,↓reduceIte,
      cast_dot,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.value32_second,narrow_one,narrow_zero]
  exact cast.trans scalar
#axiomsClean dot_support
#axiomsClean pre_inputs
#axiomsClean probability_row_zero
#axiomsClean value_col_zero
#axiomsClean zero_values_dot
#axiomsClean selected_dot
#axiomsClean output_value
end
end VeriTile.Bench.BugDetection.attn_gqa_tile_repeat.SourceGraph

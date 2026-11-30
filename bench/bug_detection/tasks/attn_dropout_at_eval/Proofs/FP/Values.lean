import bench.bug_detection.tasks.attn_dropout_at_eval.Proofs.FP.Formula
namespace VeriTile.Bench.BugDetection.attn_dropout_at_eval.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def dotOracle (rest : Algebra Carrier) : Generic.DotOracle := VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.dotOracle rest
theorem dot_support (rest : Algebra Carrier) : Generic.DotSupport (model rest) (dotOracle rest) :=
  VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.dot_support rest

def witnessState : State Carrier :=
  {VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState with mem:=fun q offset=>
    if q = "dropout_keep" then (Cell.mk TileDType.bool Bool.false)
    else VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem q offset}

theorem same_q : witnessState.mem "q"=VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem "q" := by
  funext offset
  simp [witnessState]
theorem same_k : witnessState.mem "k"=VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem "k" := by
  funext offset
  simp [witnessState]
theorem same_v : witnessState.mem "v"=VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem "v" := by
  funext offset
  simp [witnessState]

theorem original_output_value (rest : Algebra Carrier) :
    Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) Bool.false witnessState.mem 16 128 0
      ((0 : Fin 16),(0 : Fin 128),PUnit.unit)=value16 one16 := by
  have same:=Generic.original_inputs (model rest) (dotOracle rest) (dot_support rest)
    witnessState.mem VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem 16 128 0 same_q same_k same_v
  have formula:=Generic.original_formula (model rest) (dotOracle rest) (dot_support rest)
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState.mem 16 128 0
  have output:=congrFun (same.trans formula) ((0 : Fin 16),(0 : Fin 128),PUnit.unit)
  exact output.trans (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.output_value rest Bool.false)

theorem dropped_zero (rest : Algebra Carrier) (seq depth head : Nat) (i : TileIndex [seq,seq]) :
    Generic.postProbabilities (model rest) (dotOracle rest) (dot_support rest) Bool.true witnessState.mem seq depth head i=
      value16 zero16 := by
  simp only [Generic.postProbabilities,↓reduceIte]
  simp only [witnessState,ite_true,Cell.read_same,Bool.false_eq_true,↓reduceIte]
  simp only [literal_zero,cast_narrow,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.value32_second,narrow_zero]

theorem zero_word_dot : wordDot 16 (fun _=>zero16) VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.vWord=zero32 := by
  have product (j : Fin 16) : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue zero16)
      (FP.cast .fp32 .ieeeValue (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.vWord j))=zero32 := by
    by_cases first : j.val=0
    all_goals simp only [VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.vWord,first,↓reduceIte,widen_zero,widen_one,product_zero_one,product_zero]
  simp only [wordDot,product]
  apply fold_fixed
  intro j member
  exact zero_add_zero

theorem candidate_output_value (rest : Algebra Carrier) :
    Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) Bool.true witnessState.mem 16 128 0
      ((0 : Fin 16),(0 : Fin 128),PUnit.unit)=value16 zero16 := by
  let a:=Generic.postProbabilities (model rest) (dotOracle rest) (dot_support rest) Bool.true witnessState.mem 16 128 0
  let b:=Generic.vValues witnessState.mem 16 128 0
  have left : ∀ k : Fin 16,a ((0 : Fin 16),k,PUnit.unit)=value16 zero16 := by
    intro k
    exact dropped_zero rest 16 128 0 _
  have right : ∀ k : Fin 16,b (k,(0 : Fin 128),PUnit.unit)=value16 (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.vWord k) := by
    intro k
    simp only [b,Generic.vValues,Nat.zero_mul,Nat.zero_add,same_v]
    exact VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.value_at k (0 : Fin 128)
  have graph:=ordered_words rest a b (0 : Fin 16) (0 : Fin 128) (fun _=>zero16) VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.vWord left right
  have complete:=graph.trans (congrArg value32 zero_word_dot)
  have cast:=congrArg ((model rest).cast none .fp32 .bf16) complete
  have scalar : (model rest).cast none .fp32 .bf16 (value32 zero32)=value16 zero16 := by
    simp only [cast_dot,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.value32_second,narrow_zero]
  exact cast.trans scalar
def resultWord16 (drop : Bool) : FP.Value .bf16 := if drop then zero16 else one16

theorem selected_output_value (rest : Algebra Carrier) (drop : Bool) :
    Generic.resultValues (model rest) (dotOracle rest) (dot_support rest) drop witnessState.mem 16 128 0
      ((0 : Fin 16),(0 : Fin 128),PUnit.unit) = value16 (resultWord16 drop) := by
  cases drop
  · exact original_output_value rest
  · exact candidate_output_value rest
#axiomsClean selected_output_value
#axiomsClean dot_support
#axiomsClean same_q
#axiomsClean same_k
#axiomsClean same_v
#axiomsClean original_output_value
#axiomsClean dropped_zero
#axiomsClean zero_word_dot
#axiomsClean candidate_output_value
end
end VeriTile.Bench.BugDetection.attn_dropout_at_eval.SourceGraph

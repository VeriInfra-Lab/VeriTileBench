import bench.bug_detection.tasks.attn_dropout_at_eval.Proofs.FP.GenericReadback
namespace VeriTile.Bench.BugDetection.attn_dropout_at_eval.SourceGraph.Generic
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original_formula (rest : Algebra Carrier) (dot : DotOracle) (supported : DotSupport rest dot)
    (mem : RegionName → Nat → Cell Carrier) (seq depth head : Nat) :
    resultValues rest dot supported Bool.false mem seq depth head=
      VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.resultValues rest dot supported Bool.false mem seq depth head := by
  funext i
  simp only [resultValues,postProbabilities,probabilities,scores,dotValues,qValues,kValues,vValues,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.resultValues,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.probabilities,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.scores,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.dotValues,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.qValues,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.kValues,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.vValues,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  rfl

theorem original_inputs (rest : Algebra Carrier) (dot : DotOracle) (supported : DotSupport rest dot)
    (left right : RegionName → Nat → Cell Carrier) (seq depth head : Nat)
    (q : left "q"=right "q") (k : left "k"=right "k") (v : left "v"=right "v") :
    resultValues rest dot supported Bool.false left seq depth head=
      resultValues rest dot supported Bool.false right seq depth head := by
  have qs : qValues left seq depth head=qValues right seq depth head := by
    funext i
    exact congrArg (fun f=>Cell.read .bf16 (f ((head*seq+i.1.val)*depth+i.2.1.val))) q
  have ks : kValues left seq depth head=kValues right seq depth head := by
    funext i
    exact congrArg (fun f=>Cell.read .bf16 (f ((head*seq+i.2.1.val)*depth+i.1.val))) k
  have vs : vValues left seq depth head=vValues right seq depth head := by
    funext i
    exact congrArg (fun f=>Cell.read .bf16 (f ((head*seq+i.1.val)*depth+i.2.1.val))) v
  funext i
  simp only [resultValues,postProbabilities,probabilities,scores,dotValues,Bool.false_eq_true,↓reduceIte]
  rw [qs,ks,vs]
#axiomsClean original_formula
#axiomsClean original_inputs
end
end VeriTile.Bench.BugDetection.attn_dropout_at_eval.SourceGraph.Generic

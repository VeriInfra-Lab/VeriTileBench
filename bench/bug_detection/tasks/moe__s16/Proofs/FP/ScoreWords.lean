import bench.bug_detection.tasks.moe__s16.Proofs.FP.Choice
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile p32 half32 singleWord routeWord sigmoid_zero)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private theorem zero_products (i : Fin 2048) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (singleWord one16 i.val))
      (FP.cast .fp32 .ieeeValue zero16)=zero32 := by
  by_cases first : i.val=0 <;> simp only [singleWord,first,if_true,if_false] <;> decide +kernel

private theorem router_dot_zero :
    wordDot 2048 (fun i => singleWord one16 i.val) (fun _ => zero16)=zero32 := by
  unfold wordDot
  apply fold_fixed
  intro i _
  rw [zero_products]
  decide +kernel

theorem score_word (rest : Algebra Carrier) (tokens : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (row : Fin tokens) (col : Fin 128) :
    scores rest tokens mem (row,col,PUnit.unit)=value32 half32 := by
  have product := ordered_words rest (xValues tokens mem) (routerValues mem) row col
    (fun i=>singleWord one16 i.val) (fun _=>zero16) (x_lane mem sample row)
    (fun i=>router_lane mem sample (i,col,PUnit.unit))
  change dot16 rest (xValues tokens mem) (routerValues mem) (row,col,PUnit.unit)=_ at product
  unfold scores
  change (profile rest).unary p32 .sigmoid
    ((profile rest).cast p32 .bf16 .real ((profile rest).cast none .fp32 .bf16
      (dot16 rest (xValues tokens mem) (routerValues mem) (row,col,PUnit.unit))))=_
  rw [product,router_dot_zero]
  have zero : (profile rest).cast p32 .bf16 .real ((profile rest).cast none .fp32 .bf16 (value32 zero32))
      =value32 zero32 := by
    change value32 (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue zero32))=value32 zero32
    exact congrArg value32 (by decide +kernel)
  rw [zero]
  exact sigmoid_zero rest p32

theorem initial_scores (rest : Algebra Carrier) (tokens : Nat) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) : scores rest tokens mem=remainingWords tokens 0 := by
  funext i
  rcases i with ⟨row,col,⟨⟩⟩
  rw [score_word rest tokens mem sample]
  simp [remainingWords,routeWord]

#axiomsClean score_word
#axiomsClean initial_scores
end
end VeriTile.Triton.FP.MoEPacked

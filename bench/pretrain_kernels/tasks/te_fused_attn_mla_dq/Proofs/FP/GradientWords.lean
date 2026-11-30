import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Causal
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000

private theorem fp32_probability_zero_cases : ∀ (n : Fin 128) (active : Bool),
    FP.mul .ieeeValue zero32
      (FP.div .ieeeValue (laneWeight active) (countWord (n.val+1)))=zero32 := by
  decide +kernel

theorem fp32_probability_zero (row key : Nat) :
    FP.mul .ieeeValue zero32 (causalProbability row key)=zero32 := by
  have low := visible_count_positive row
  have high := visible_count_bounded row
  let i : Fin 128 := ⟨countVisible row-1,by omega⟩
  have exactSize : i.val+1=countVisible row := by dsimp [i]; omega
  have product := fp32_probability_zero_cases i (visible row key)
  rw [exactSize] at product
  exact product

theorem old_zero_gradient_selected :
    FP.mul .ieeeValue zero32 nan32=nan32 ∧
    FP.sub .ieeeValue zero32 nan32=nan32 ∧
    FP.mul .ieeeValue nan32 nan32=nan32 := by decide +kernel

theorem old_gradient_scale :
    FP.mul .ieeeValue nan16 (FP.cast .bf16 .ieeeValue coefficient32)=nan16 := by
  decide +kernel

theorem new_gradient_scale :
    FP.mul .ieeeValue zero32 coefficient32=zero32 := by
  decide +kernel

theorem finite_q_zero (i : Nat) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (queryWord i)) zero32=zero32 := by
  by_cases first : i=0
  · simp only [queryWord,first,if_true]; decide +kernel
  · by_cases second : i=1
    · simp only [queryWord,first,second,if_false,if_true]; decide +kernel
    · simp only [queryWord,first,second,if_false]; decide +kernel

#axiomsClean fp32_probability_zero
#axiomsClean old_zero_gradient_selected
#axiomsClean old_gradient_scale
#axiomsClean new_gradient_scale
#axiomsClean finite_q_zero
end
end VeriTile.Triton.FP.TEMlaPair.Forward

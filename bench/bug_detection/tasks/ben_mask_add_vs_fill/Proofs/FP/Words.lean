import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Model
import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Words
namespace VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
abbrev zero32 := FP.Value.zero .fp32
abbrev one32 := FP.ScalarOpsLaws.one .fp32
abbrev nan32 := FP.Value.qNaN .fp32
abbrev inf32 := FP.Value.infinity .fp32 Bool.true
abbrev zero16 := FP.Value.zero .bf16
abbrev one16 := FP.ScalarOpsLaws.one .bf16
abbrev nan16 := FP.Value.qNaN .bf16

theorem add_nan (x : FP.Value .fp32) : FP.add .ieeeValue nan32 x=nan32 := by
  have decoded : nan32.decode=.nan Bool.false Bool.false (2^22) := by decide +kernel
  cases h : x.decode <;>
    simp only [FP.add,FP.prepare,FP.Config.ieeeValue,Bool.false_and,Bool.false_eq_true,↓reduceIte,decoded,h]
theorem nan_add (x : FP.Value .fp32) : FP.add .ieeeValue x nan32=nan32 := by
  rw [FP.ScalarOpsLaws.add_comm]
  exact add_nan x
theorem sub_nan (x : FP.Value .fp32) : FP.sub .ieeeValue nan32 x=nan32 := add_nan x.neg
theorem mul_nan (x : FP.Value .fp32) : FP.mul .ieeeValue nan32 x=nan32 := by
  have decoded : nan32.decode=.nan Bool.false Bool.false (2^22) := by decide +kernel
  cases h : x.decode <;>
    simp only [FP.mul,FP.prepare,FP.Config.ieeeValue,Bool.false_and,Bool.false_eq_true,↓reduceIte,decoded,h]
theorem div_nan (x : FP.Value .fp32) : FP.div .ieeeValue x nan32=nan32 := by
  have decoded : nan32.decode=.nan Bool.false Bool.false (2^22) := by decide +kernel
  cases h : x.decode <;>
    simp only [FP.div,FP.prepare,FP.Config.ieeeValue,Bool.false_and,Bool.false_eq_true,↓reduceIte,decoded,h]

theorem widen_zero : FP.cast .fp32 .ieeeValue zero16=zero32 := by decide +kernel
theorem widen_one : FP.cast .fp32 .ieeeValue one16=one32 := by decide +kernel
theorem widen_nan : FP.cast .fp32 .ieeeValue nan16=nan32 := by decide +kernel
theorem narrow_zero : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
theorem narrow_one : FP.cast .bf16 .ieeeValue one32=one16 := by decide +kernel
theorem narrow_nan : FP.cast .bf16 .ieeeValue nan32=nan16 := by decide +kernel
theorem product_zero : FP.mul .ieeeValue zero32 zero32=zero32 := by decide +kernel
theorem product_zero_nan : FP.mul .ieeeValue zero32 nan32=nan32 := by decide +kernel
theorem product_one : FP.mul .ieeeValue one32 one32=one32 := by decide +kernel
theorem product_zero_one : FP.mul .ieeeValue zero32 one32=zero32 := by decide +kernel
theorem zero_add_zero : FP.add .ieeeValue zero32 zero32=zero32 := by decide +kernel
theorem zero_add_one : FP.add .ieeeValue zero32 one32=one32 := by decide +kernel
theorem one_add_zero : FP.add .ieeeValue one32 zero32=one32 := by decide +kernel
theorem zero_sub_zero : FP.sub .ieeeValue zero32 zero32=zero32 := by decide +kernel
theorem inf_sub_zero : FP.sub .ieeeValue inf32 zero32=inf32 := by decide +kernel
theorem zero_div_one : FP.div .ieeeValue zero32 one32=zero32 := by decide +kernel
theorem one_div_one : FP.div .ieeeValue one32 one32=one32 := by decide +kernel
theorem max_inf_zero : FP.MaximumExact.maximumValue inf32 zero32=zero32 := by decide +kernel
theorem max_zero_inf : FP.MaximumExact.maximumValue zero32 inf32=zero32 := by decide +kernel
theorem max_zero_zero : FP.MaximumExact.maximumValue zero32 zero32=zero32 := by decide +kernel
theorem max_zero_nan : FP.MaximumExact.maximumValue zero32 nan32=zero32 := by decide +kernel

theorem scale_product_zero : FP.mul .ieeeValue zero32 scaleWord=zero32 := by decide +kernel
/-- Half-ulp bounds certify the positive nearest FP32 root of 1/128. -/
theorem scale_root_bounds :
    ((scaleWord.toRat?.getD 0)-1/(2^28 : Rat))^2 < 1/128 ∧
      (1/128 : Rat)<((scaleWord.toRat?.getD 0)+1/(2^28 : Rat))^2 := by decide +kernel

theorem exp_zero (rest : Algebra Carrier) : FP.ExponentialExact.tlExp (expResidual rest) zero32=one32 :=
  FP.ExponentialExact.tl_exp_zero _ Bool.false
theorem exp_inf (rest : Algebra Carrier) : FP.ExponentialExact.tlExp (expResidual rest) inf32=zero32 :=
  FP.ExponentialExact.tl_exp_neg_inf _
theorem exp_nan (rest : Algebra Carrier) : FP.ExponentialExact.tlExp (expResidual rest) nan32=nan32 := by
  unfold FP.ExponentialExact.tlExp
  rw [mul_nan]
  rfl

abbrev fold_fixed := @VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.fold_fixed

def wordDot (width : Nat) (a b : Fin width → FP.Value .bf16) : FP.Value .fp32 :=
  (List.finRange width).foldl (fun acc k=>FP.add .ieeeValue acc
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (a k)) (FP.cast .fp32 .ieeeValue (b k)))) zero32

theorem dot_zero (width : Nat) : wordDot width (fun _=>zero16) (fun _=>zero16)=zero32 := by
  simp only [wordDot,widen_zero,product_zero]
  apply fold_fixed
  intro k member
  exact zero_add_zero

theorem dot_nan (width : Nat) : wordDot (width+1) (fun _=>zero16) (fun _=>nan16)=nan32 := by
  simp only [wordDot,widen_zero,widen_nan,product_zero_nan]
  rw [List.finRange_succ_eq_map,List.foldl_cons,nan_add]
  apply fold_fixed
  intro k member
  exact add_nan _

theorem dot_indicator (width : Nat) :
    wordDot (width+1) (fun k=>if k.val=0 then one16 else zero16) (fun _=>one16)=one32 := by
  simp only [wordDot]
  rw [List.finRange_succ_eq_map width,List.foldl_cons]
  change ((List.finRange width).map Fin.succ).foldl _ (FP.add .ieeeValue zero32 (FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue one16) (FP.cast .fp32 .ieeeValue one16)))=one32
  rw [widen_one,product_one,zero_add_one]
  apply fold_fixed
  intro k member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
  have notfirst : j.succ.val≠0 := by simp
  simp only [notfirst,↓reduceIte,widen_zero,widen_one,product_zero_one,one_add_zero]

#axiomsClean add_nan
#axiomsClean nan_add
#axiomsClean sub_nan
#axiomsClean mul_nan
#axiomsClean div_nan
#axiomsClean scale_root_bounds
#axiomsClean exp_zero
#axiomsClean exp_inf
#axiomsClean exp_nan
#axiomsClean dot_zero
#axiomsClean dot_nan
#axiomsClean dot_indicator
end
end VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph

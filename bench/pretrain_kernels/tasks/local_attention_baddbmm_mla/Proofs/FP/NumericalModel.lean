import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreWords
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6900000

def profile (mla : Bool) (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Triton.FP.FiniteMaskAttention.model rest
  {base with
    literal := fun p d x =>
      if x=scaleLiteral mla then value32 (scaleWord mla) else base.literal p d x
    unary := fun p op a => match op with
      | .exp => if a.2=shifted mla then value32 zero32 else base.unary p op a
      | _ => base.unary p op a }

theorem scale_literal (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) :
    (profile mla rest).literal p d (scaleLiteral mla)=value32 (scaleWord mla) := by simp [profile]

theorem huge_literal (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) :
    (profile mla rest).literal p d (-338953138925153547590470800371487866880.0) =
      value32 BaddbmmMask.originalMask := by
  classical
  have no : (-338953138925153547590470800371487866880.0 : ℝ) ≠ scaleLiteral mla := by
    cases mla <;> norm_num [scaleLiteral]
  simp only [profile,no,if_false]
  simp only [VeriTile.Triton.FP.FiniteMaskAttention.model,
    show (-338953138925153547590470800371487866880.0 : ℝ) ≠ (-10000.0 : ℝ) by norm_num,if_false,if_true]

theorem moderate_literal (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) :
    (profile mla rest).literal p d (-10000.0)=value32 BaddbmmMask.candidateMask := by
  classical
  have no : (-10000.0 : ℝ) ≠ scaleLiteral mla := by cases mla <;> norm_num [scaleLiteral]
  simp [profile,no,VeriTile.Triton.FP.FiniteMaskAttention.model]

theorem zero_literal (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType) :
    (profile mla rest).literal p .real 0=value32 zero32 := by
  classical
  have no : (0:ℝ) ≠ scaleLiteral mla := by cases mla <;> norm_num [scaleLiteral]
  simpa only [profile,no,if_false] using VeriTile.Triton.FP.FiniteMaskAttention.literal_zero rest p

theorem zero_decimal_literal (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType) :
    (profile mla rest).literal p .real 0.0=value32 zero32 := by
  rw [show (0.0 : ℝ) = 0 by norm_num]
  exact zero_literal mla rest p

theorem exp_zero_profile (mla : Bool) (rest : Algebra Carrier) :
    (profile mla rest).unary (some .fp32) .exp (value32 zero32)=value32 one32 := by
  have different : zero32≠shifted mla := by cases mla <;> decide +kernel
  have eq : (value32 zero32).2 ≠ shifted mla := different
  simpa only [profile,eq,if_false] using VeriTile.Triton.FP.FiniteMaskAttention.exp_zero_word rest

theorem exp_mask_profile (mla : Bool) (rest : Algebra Carrier) :
    (profile mla rest).unary (some .fp32) .exp (value32 BaddbmmMask.originalMask)=value32 zero32 := by
  have different : BaddbmmMask.originalMask≠shifted mla := by cases mla <;> decide +kernel
  have eq : (value32 BaddbmmMask.originalMask).2 ≠ shifted mla := different
  simpa only [profile,eq,if_false] using
    VeriTile.Triton.FP.FiniteMaskAttention.exp_underflow rest BaddbmmMask.originalMask (Or.inl rfl)

theorem exp_shift_profile (mla : Bool) (rest : Algebra Carrier) :
    (profile mla rest).unary (some .fp32) .exp (value32 (shifted mla))=value32 zero32 := by
  have eq : (value32 (shifted mla)).2 = shifted mla := rfl
  simp only [profile,eq,if_true]

def oracle (rest : Algebra Carrier) (m k n : Nat)
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) :
    Values Carrier (FloatDType.fp32.toTileDType) [m,n] :=
  VeriTile.Triton.FP.FiniteMaskAttention.dotOracle rest a b

theorem dot_supported (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) :
    (profile mla rest).dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) a b=some (oracle rest m k n a b) :=
  VeriTile.Triton.FP.FiniteMaskAttention.dot_support rest p a b

theorem profile_max {rows cols : Nat} (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType)
    (keep : Bool) (values : Values Carrier .real [rows,cols]) (row : Fin rows) :
    (profile mla rest).reduceMax p (shape:=[rows,cols]) 1 keep values
      (match keep with | Bool.false => (row,PUnit.unit) | Bool.true => (row,(0 : Fin 1),PUnit.unit)) =
    value32 ((List.finRange cols).foldl
      (fun acc j=>FP.MaximumExact.maximumValue acc (values (row,j,PUnit.unit)).2) inf32) := by
  cases keep <;> rfl

theorem profile_sum {rows cols : Nat} (mla : Bool) (rest : Algebra Carrier) (p : Option ComputeDType)
    (keep : Bool) (values : Values Carrier .real [rows,cols]) (row : Fin rows) :
    (profile mla rest).reduceSum p (shape:=[rows,cols]) 1 keep values
      (match keep with | Bool.false => (row,PUnit.unit) | Bool.true => (row,(0 : Fin 1),PUnit.unit)) =
    value32 ((List.finRange cols).foldl
      (fun acc j=>FP.add .ieeeValue acc (values (row,j,PUnit.unit)).2) zero32) := by
  cases keep <;> rfl

#axiomsClean exp_zero_profile
#axiomsClean exp_mask_profile
#axiomsClean exp_shift_profile
#axiomsClean dot_supported
#axiomsClean profile_max
#axiomsClean profile_sum
end
end VeriTile.Triton.FP.BaddbmmMask

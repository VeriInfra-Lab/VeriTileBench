import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Profile
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords
import Mathlib.Analysis.Complex.ExponentialBounds

namespace VeriTile.Triton.FP.FiniteMaskAttention
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

def q16 := FP.Value.ofBits .bf16 0x4480
def k16 := FP.Value.ofBits .bf16 0xc480
def dotWord := FP.Value.ofBits .fp32 0xc9800000
def score32 := FP.Value.ofBits .fp32 0xc7b50000
def originalMask := FP.Value.ofBits .fp32 0xff7f0000
def candidateMask := FP.Value.ofBits .fp32 0xc61c4000
def candidateShifted := FP.Value.ofBits .fp32 0xc7a17800

def fillValue (candidate : Bool) := if candidate then candidateMask else originalMask
def maxValue (candidate : Bool) := if candidate then candidateMask else score32

def qWord (lane : Nat) := if lane=0 then q16 else zero16
def kWord (lane : Nat) := if lane=0 then k16 else zero16
def vWord (seq off : Nat) := if off%(seq*128)=0 then one16 else zero16

def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with
    literal := fun p d x =>
      if x=(-10000.0 : ℝ) then value32 candidateMask
      else if x=(-338953138925153547590470800371487866880.0 : ℝ) then value32 originalMask
      else base.literal p d x
    cast := fun p source target x => match source,target with
      | .fp32,.real => value32 x.2
      | _,_ => base.cast p source target x
    unary := fun p op a => match op with
      | .exp =>
        if a.2=originalMask ∨ a.2=candidateShifted then value32 zero32 else base.unary p op a
      | _ => base.unary p op a }

theorem original_mask_rational :
    originalMask.toRat?=some (-338953138925153547590470800371487866880) := by decide +kernel
theorem replacement_mask_rational : candidateMask.toRat?=some (-10000) := by decide +kernel
theorem candidate_shift_rational : candidateShifted.toRat?=some (-82672) := by decide +kernel

theorem underflow (x : ℝ) (h : x ≤ -150) : 0<Real.exp x ∧ Real.exp x<1/(2:ℝ)^150 := by
  refine ⟨Real.exp_pos _,?_⟩
  have power : (Real.exp (-1))^150 < (1/2 : ℝ)^150 :=
    pow_lt_pow_left₀ Real.exp_neg_one_lt_half (Real.exp_pos _).le (by decide)
  have value : Real.exp (-150) = (Real.exp (-1))^150 := by
    rw [←Real.exp_nat_mul]
    norm_num
  have half : (1/2 : ℝ)^150=1/(2:ℝ)^150 := by ring
  rw [←value,half] at power
  exact (Real.exp_le_exp.mpr h).trans_lt power

theorem original_exp_bound :
    0 < Real.exp (-338953138925153547590470800371487866880) ∧
    Real.exp (-338953138925153547590470800371487866880) < 1/(2:ℝ)^150 :=
  underflow _ (by norm_num)

theorem replacement_exp_bound :
    0 < Real.exp (-82672) ∧ Real.exp (-82672) < 1/(2:ℝ)^150 := underflow _ (by norm_num)

theorem qk_fold (n : Nat) :
    wordDot (n+1) (fun i=>qWord i.val) (fun i=>kWord i.val)=dotWord := by
  unfold wordDot
  rw [List.finRange_succ,List.foldl_cons]
  have initial : FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (qWord 0)) (FP.cast .fp32 .ieeeValue (kWord 0)))=dotWord := by
    decide +kernel
  change ((List.finRange n).map Fin.succ).foldl
    (fun acc j => FP.add .ieeeValue acc
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (qWord j.val))
        (FP.cast .fp32 .ieeeValue (kWord j.val))))
    (FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (qWord 0))
      (FP.cast .fp32 .ieeeValue (kWord 0))))=dotWord
  rw [initial]
  apply fold_fixed
  intro i hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  have nonzero : k.succ.val≠0 := by simp
  simp only [qWord,kWord,if_neg nonzero,widen_zero,product_zero]
  decide +kernel

theorem literal_original (rest : Algebra Carrier) :
    (model rest).literal (some .fp32) .real (-338953138925153547590470800371487866880.0) =
      value32 originalMask := by
  simp [model,show (-338953138925153547590470800371487866880.0 : ℝ) ≠ (-10000.0 : ℝ) by norm_num]

theorem literal_replacement (rest : Algebra Carrier) :
    (model rest).literal none .real (-10000.0) = value32 candidateMask := by simp [model]

theorem literal_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0=value32 zero32 := by
  simpa only [model,show (0:ℝ)≠(-10000.0:ℝ) by norm_num,
    show (0:ℝ)≠(-338953138925153547590470800371487866880.0:ℝ) by norm_num,if_false]
    using VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.literal_zero rest p

theorem exp_zero_word (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 zero32)=value32 one32 := by
  have unequal : ¬(zero32=originalMask ∨ zero32=candidateShifted) := by decide +kernel
  change (if zero32=originalMask ∨ zero32=candidateShifted then value32 zero32 else
    value32 (FP.ExponentialExact.tlExp (expResidual rest) zero32))=_
  rw [if_neg unequal,exp_zero]

theorem exp_underflow (rest : Algebra Carrier) (word : FP.Value .fp32)
    (h : word=originalMask ∨ word=candidateShifted) :
    (model rest).unary (some .fp32) .exp (value32 word)=value32 zero32 := by
  change (if word=originalMask ∨ word=candidateShifted then value32 zero32 else
    value32 (FP.ExponentialExact.tlExp (expResidual rest) word))=_
  rw [if_pos h]

#axiomsClean qk_fold
#axiomsClean literal_original
#axiomsClean original_exp_bound
#axiomsClean replacement_exp_bound
end
end VeriTile.Triton.FP.FiniteMaskAttention

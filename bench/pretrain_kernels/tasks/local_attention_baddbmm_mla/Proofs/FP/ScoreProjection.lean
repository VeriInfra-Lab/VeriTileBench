import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.FirstRow

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero16 zero32)
noncomputable section
set_option maxRecDepth 12500
set_option maxHeartbeats 5000000

def scaledBF16 (mla candidate : Bool) : FP.Value .bf16 :=
  if candidate then FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (dotWord mla) (scaleWord mla))
  else FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue (dotWord mla)) (FP.cast .bf16 .ieeeValue (scaleWord mla))

def lowBF16 (blocked : Bool) : FP.Value .bf16 :=
  if blocked then FP.cast .bf16 .ieeeValue BaddbmmMask.originalMask else zero16

theorem exact_scale (mla : Bool) (rest : Algebra Carrier) :
    (profile mla rest).cast none .bf16 .bf16
      ((profile mla rest).binary none .bf16 .mul (value16 (FP.cast .bf16 .ieeeValue (dotWord mla)))
        ((profile mla rest).cast none .real .bf16 ((profile mla rest).literal none .real (scaleLiteral mla)))) =
    value16 (scaledBF16 mla Bool.false) := by
  rw [scale_literal]
  rfl

theorem exact_new_scale (mla : Bool) (rest : Algebra Carrier) :
    (profile mla rest).cast none .fp32 .bf16
      ((profile mla rest).binary none .fp32 .mul (value32 (dotWord mla))
        ((profile mla rest).literal none .fp32 (scaleLiteral mla))) =
    value16 (scaledBF16 mla Bool.true) := by
  rw [scale_literal]
  rfl

theorem exact_mask (mla blocked : Bool) (rest : Algebra Carrier) :
    (profile mla rest).cast none .bf16 .bf16
      (if blocked then
        (profile mla rest).cast none .real .bf16
          ((profile mla rest).literal none .real (-338953138925153547590470800371487866880.0))
      else (profile mla rest).cast none .real .bf16
        ((profile mla rest).literal none .real 0.0)) = value16 (lowBF16 blocked) := by
  cases blocked
  · simp only [Bool.false_eq_true,if_false,zero_decimal_literal]
    have z : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
    exact congrArg value16 z
  · simp only [if_true,huge_literal]
    rfl

def originalBF (mla blocked : Bool) : FP.Value .bf16 :=
  FP.add .ieeeValue (scaledBF16 mla Bool.false) (lowBF16 blocked)

theorem mask_add (mla blocked : Bool) (rest : Algebra Carrier) :
    (profile mla rest).cast none .bf16 .bf16
      ((profile mla rest).binary none .bf16 .add (value16 (scaledBF16 mla Bool.false))
        (value16 (lowBF16 blocked))) = value16 (originalBF mla blocked) := rfl

theorem masked_score (mla : Bool) (rest : Algebra Carrier) (k : Nat) :
    (profile mla rest).cast (some .fp32) .bf16 .real
      (value16 (originalBF mla (decide (k ≠ 0)))) =
    value32 (scoreAt mla Bool.false k) := by
  have old (blocked : Bool) :
      FP.cast .fp32 .ieeeValue (originalBF mla blocked) =
        if blocked then BaddbmmMask.originalMask else scoreWord mla Bool.false := by
    cases mla <;> cases blocked <;> decide +kernel
  change value32 (FP.cast .fp32 .ieeeValue (originalBF mla (decide (k ≠ 0)))) = _
  rw [old]
  by_cases key : k=0 <;> simp [scoreAt,key,VeriTile.Triton.FP.FiniteMaskAttention.fillValue]

theorem widened_candidate (mla : Bool) (rest : Algebra Carrier) :
    (profile mla rest).cast (some .fp32) .bf16 .real (value16 (scaledBF16 mla Bool.true)) =
      value32 (scoreWord mla Bool.true) := rfl

theorem filled_candidate (mla : Bool) (rest : Algebra Carrier) (k : Nat) :
    (profile mla rest).cast (some .fp32) .real .real
      (if decide (k ≠ 0) then (profile mla rest).literal (some .fp32) .real (-10000.0)
      else value32 (scoreWord mla Bool.true)) = value32 (scoreAt mla Bool.true k) := by
  by_cases key : k=0
  · simp [scoreAt,key]
    rfl
  · simp [scoreAt,key,moderate_literal,VeriTile.Triton.FP.FiniteMaskAttention.fillValue]
    rfl

#axiomsClean exact_scale
#axiomsClean exact_new_scale
#axiomsClean exact_mask
#axiomsClean masked_score
#axiomsClean filled_candidate
end
end VeriTile.Triton.FP.BaddbmmMask

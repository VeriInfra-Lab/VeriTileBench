import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NumericalModel

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6800000

def exponentAt (candidate : Bool) (key : Nat) : FP.Value .fp32 :=
  if (decide (key=0) != candidate) then one32 else zero32

def denomWord (candidate : Bool) : FP.Value .fp32 :=
  if candidate then FP.round .fp32 .ieeeValue 127 else one32

def probabilityAt (candidate : Bool) (key : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (exponentAt candidate key) (denomWord candidate))

theorem seed_max (mla candidate : Bool) :
    FP.MaximumExact.maximumValue inf32 (scoreWord mla candidate)=scoreWord mla candidate := by
  cases mla <;> cases candidate <;> decide +kernel

theorem first_mask (mla candidate : Bool) :
    FP.MaximumExact.maximumValue (scoreWord mla candidate)
      (VeriTile.Triton.FP.FiniteMaskAttention.fillValue candidate)=maxValue mla candidate := by
  cases mla <;> cases candidate <;> decide +kernel

theorem later_mask (mla candidate : Bool) :
    FP.MaximumExact.maximumValue (maxValue mla candidate)
      (VeriTile.Triton.FP.FiniteMaskAttention.fillValue candidate)=maxValue mla candidate := by
  cases mla <;> cases candidate <;> decide +kernel

theorem max_word (mla candidate : Bool) :
    (List.finRange 128).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (scoreAt mla candidate j.val)) inf32 =
      maxValue mla candidate := by
  rw [VeriTile.Triton.FP.FiniteMaskAttention.finRange_two 126,List.foldl_cons,List.foldl_cons]
  change ((List.finRange 126).map (fun (j : Fin 126)=>j.succ.succ)).foldl
    (fun acc j=>FP.MaximumExact.maximumValue acc (scoreAt mla candidate j.val))
    (FP.MaximumExact.maximumValue (FP.MaximumExact.maximumValue inf32 (scoreWord mla candidate))
      (VeriTile.Triton.FP.FiniteMaskAttention.fillValue candidate)) = _
  rw [seed_max,first_mask]
  apply fold_fixed
  intro j member
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
  have nonzero : k.succ.succ.val≠0 := by simp
  simp only [scoreAt,if_neg nonzero,later_mask]

theorem subtract_word (mla : Bool) (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile mla rest).binary (some .fp32) .real .sub (value32 a) (value32 b) =
      value32 (FP.sub .ieeeValue a b) := rfl

theorem exponent_word (mla candidate : Bool) (rest : Algebra Carrier) (key : Nat) :
    (profile mla rest).unary (some .fp32) .exp
      ((profile mla rest).binary (some .fp32) .real .sub
        (value32 (scoreAt mla candidate key)) (value32 (maxValue mla candidate)))=value32 (exponentAt candidate key) := by
  have keep : FP.sub .ieeeValue (scoreWord mla Bool.false) (scoreWord mla Bool.false)=zero32 := by
    cases mla <;> decide +kernel
  have masked : FP.sub .ieeeValue BaddbmmMask.originalMask (scoreWord mla Bool.false)=
      BaddbmmMask.originalMask := by cases mla <;> decide +kernel
  have fill : FP.sub .ieeeValue BaddbmmMask.candidateMask BaddbmmMask.candidateMask=zero32 := by decide +kernel
  cases candidate <;> by_cases firstKey : key=0
  · simpa [subtract_word,scoreAt,maxValue,exponentAt,firstKey,keep] using exp_zero_profile mla rest
  · simpa [subtract_word,scoreAt,maxValue,exponentAt,firstKey,VeriTile.Triton.FP.FiniteMaskAttention.fillValue,masked]
      using exp_mask_profile mla rest
  · simpa [subtract_word,scoreAt,maxValue,exponentAt,firstKey,shifted] using exp_shift_profile mla rest
  · simpa [subtract_word,scoreAt,maxValue,exponentAt,firstKey,VeriTile.Triton.FP.FiniteMaskAttention.fillValue,fill]
      using exp_zero_profile mla rest

theorem denominator_word (candidate : Bool) :
    (List.finRange 128).foldl (fun acc j=>FP.add .ieeeValue acc (exponentAt candidate j.val)) zero32=
      denomWord candidate := by
  cases candidate <;> decide +kernel

theorem first_probability (candidate : Bool) :
    probabilityAt candidate 0=if candidate then zero16 else one16 := by
  cases candidate <;> decide +kernel

theorem projected_dot (candidate : Bool) :
    wordDot 128 (fun j=>probabilityAt candidate j.val)
      (fun j=>if j.val=0 then one16 else zero16)=
      if candidate then zero32 else one32 := by
  cases candidate <;> decide +kernel

#axiomsClean max_word
#axiomsClean exponent_word
#axiomsClean denominator_word
#axiomsClean projected_dot
end
end VeriTile.Triton.FP.BaddbmmMask

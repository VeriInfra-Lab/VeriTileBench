import bench.bug_detection.tasks.attn_qknorm_wrong_dim.Proofs.FP.NormValues
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords

namespace VeriTile.Triton.FP.QKNormDimension
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph hiding nan16
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

def focus : TileIndex [16,128] := (0,0,PUnit.unit)
def baseWord (j : Fin 16) := if j.val=0 then zero32 else inf32
def expWord (j : Fin 16) := if j.val=0 then one32 else zero32
def probWord (j : Fin 16) := if j.val=0 then one16 else zero16

theorem scalar_zero (rest : Algebra Carrier) :
    (profile rest).literal p32 .real 0=value32 zero32 := by
  change (if (0:ℝ)=2048 then value32 (VeriTile.Triton.FP.LayerNormWelford.fromNatWord 2048)
    else if (0:ℝ)=256 then value32 (VeriTile.Triton.FP.LayerNormWelford.fromNatWord 256)
    else if (0:ℝ)=0.000001 then value32 VeriTile.Triton.FP.LayerNormWelford.eps32
    else (model rest).literal p32 .real 0)=_
  rw [if_neg (by norm_num),if_neg (by norm_num),if_neg (by norm_num)]
  exact literal_zero rest p32

theorem masking (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile rest).cast p32 .real .real
      ((profile rest).binary p32 .real .add
        ((profile rest).binary p32 .real .mul
          ((profile rest).cast p32 .bf16 .real ((profile rest).cast none .fp32 .bf16 (value32 a)))
          (value32 scaleWord))
        (value32 b))=
      value32 (FP.add .ieeeValue (FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue a)) scaleWord) b) := rfl

theorem model_neg_inf (rest : Algebra Carrier) : (profile rest).negInf=value32 inf32 := rfl

theorem score_word (rest : Algebra Carrier) (candidate : Bool)
    (mem : RegionName → Nat → Cell Carrier) (sample : SampleMemory mem) (j : Fin 16) :
    scores rest (normalizedQuery rest candidate mem 0) (normalizedKey rest candidate mem 0)
      (0,j,PUnit.unit)=value32 (if candidate then nan32 else baseWord j) := by
  let qw := fun _ : Fin 128=>if candidate then nan16 else zero16
  let kv := fun _ : Fin 128=>zero16
  have exactDot := ordered_words rest (normalizedQuery rest candidate mem 0) (normalizedKey rest candidate mem 0)
    (0 : Fin 16) j qw kv (query_norm_word rest candidate mem sample 0) (fun i=>key_norm_word rest candidate mem sample 0 i j)
  have wordDotExact : wordDot 128 qw kv=(if candidate then nan32 else zero32) := by
    cases candidate
    · exact dot_zero 128
    · change wordDot 128 (fun _=>nan16) (fun _=>zero16)=nan32
      decide +kernel
  have dotValue : dot rest (normalizedQuery rest candidate mem 0) (normalizedKey rest candidate mem 0)
      (0,j,PUnit.unit)=value32 (if candidate then nan32 else zero32) :=
    exactDot.trans (congrArg value32 wordDotExact)
  unfold scores
  dsimp only
  rw [dotValue,exact_scale,scalar_zero,model_neg_inf]
  have condition : (0 : Fin 16).val<j.val ↔ j.val≠0 := by change 0<j.val ↔ _; omega
  by_cases h : j.val=0
  · rw [if_neg (fun enabled=>condition.mp enabled h),masking]
    cases candidate
    · simp only [baseWord,h,if_true,if_false]
      change value32 (FP.add .ieeeValue (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue
        (FP.cast .bf16 .ieeeValue zero32)) scaleWord) zero32)=value32 zero32
      decide +kernel
    · simp only [if_pos rfl,if_true]
      decide +kernel
  · rw [if_pos (condition.mpr h),masking]
    cases candidate
    · simp only [baseWord,h,if_false]
      change value32 (FP.add .ieeeValue (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue
        (FP.cast .bf16 .ieeeValue zero32)) scaleWord) inf32)=value32 inf32
      decide +kernel
    · simp only [if_pos rfl,if_true]
      decide +kernel

theorem orig_max (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (sample : SampleMemory mem) :
    (profile rest).reduceMax p32 (shape:=[16,16]) 1 Bool.true
      (scores rest (normalizedQuery rest Bool.false mem 0) (normalizedKey rest Bool.false mem 0))
      ((0:Fin 16),0,PUnit.unit)=value32 zero32 := by
  let s := scores rest (normalizedQuery rest Bool.false mem 0) (normalizedKey rest Bool.false mem 0)
  have lanes : (fun j : Fin 16=>(s (0,j,PUnit.unit)).2)=baseWord := by
    funext j
    exact congrArg Prod.snd (score_word rest Bool.false mem sample j)
  have folded := congrArg (fun f : Fin 16 → FP.Value .fp32=>value32
    ((List.finRange 16).foldl (fun a j=>FP.MaximumExact.maximumValue a (f j)) inf32)) lanes
  have word : (List.finRange 16).foldl (fun a j=>FP.MaximumExact.maximumValue a (baseWord j)) inf32=zero32 := by decide +kernel
  exact (maximum_row rest p32 s 0).trans (folded.trans (congrArg value32 word))

theorem model_exp (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile rest).unary p32 .exp ((profile rest).binary p32 .real .sub (value32 a) (value32 b))=
    value32 (FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue a b)) := rfl

theorem orig_exp (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (sample : SampleMemory mem) (j : Fin 16) :
    exponentials rest (scores rest (normalizedQuery rest Bool.false mem 0) (normalizedKey rest Bool.false mem 0))
      (0,j,PUnit.unit)=value32 (expWord j) := by
  have diff := congrArg₂ ((profile rest).binary p32 .real .sub)
    (score_word rest Bool.false mem sample j) (orig_max rest mem sample)
  refine (congrArg ((profile rest).unary p32 .exp) diff).trans ?_
  change (profile rest).unary p32 .exp ((profile rest).binary p32 .real .sub (value32 (baseWord j)) (value32 zero32))=_
  rw [model_exp]
  by_cases h : j.val=0 <;> simp only [baseWord,expWord,h,if_true,if_false,zero_sub_zero,inf_sub_zero,exp_zero,exp_inf]

theorem cand_exp (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) (sample : SampleMemory mem) (j : Fin 16) :
    exponentials rest (scores rest (normalizedQuery rest Bool.true mem 0) (normalizedKey rest Bool.true mem 0))
      (0,j,PUnit.unit)=value32 nan32 := by
  let s := scores rest (normalizedQuery rest Bool.true mem 0) (normalizedKey rest Bool.true mem 0)
  let maximum := (profile rest).reduceMax p32 (shape:=[16,16]) 1 Bool.true s ((0:Fin 16),0,PUnit.unit)
  have sourceScore : s (0,j,PUnit.unit)=value32 nan32 := score_word rest Bool.true mem sample j
  have arbitrary (x : Carrier) :
      (profile rest).unary p32 .exp ((profile rest).binary p32 .real .sub (value32 nan32) x)=value32 nan32 := by
    change value32 (FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue nan32 x.2))=_
    rw [sub_nan,exp_nan]
  change (profile rest).unary p32 .exp ((profile rest).binary p32 .real .sub (s (0,j,PUnit.unit)) maximum)=_
  rw [sourceScore]
  exact arbitrary maximum

theorem orig_probability (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (j : Fin 16) :
    probabilities rest (normalizedQuery rest Bool.false mem 0) (normalizedKey rest Bool.false mem 0)
      (0,j,PUnit.unit)=value16 (probWord j) := by
  let e := exponentials rest (scores rest (normalizedQuery rest Bool.false mem 0) (normalizedKey rest Bool.false mem 0))
  have lanes : (fun i : Fin 16=>(e (0,i,PUnit.unit)).2)=expWord := by
    funext i
    exact congrArg Prod.snd (orig_exp rest mem sample i)
  have folded := congrArg (fun f : Fin 16 → FP.Value .fp32=>value32
    ((List.finRange 16).foldl (fun a k=>FP.add .ieeeValue a (f k)) zero32)) lanes
  have sum : (List.finRange 16).foldl (fun a k=>FP.add .ieeeValue a (expWord k)) zero32=one32 := by decide +kernel
  have total := (sum_row rest p32 e 0).trans (folded.trans (congrArg value32 sum))
  have both := congrArg₂ ((profile rest).binary p32 .real .div) (orig_exp rest mem sample j) total
  refine (congrArg ((profile rest).cast none .real .bf16) both).trans ?_
  rw [div_word,narrow_word]
  by_cases h : j.val=0 <;> simp only [expWord,probWord,h,if_true,if_false,one_div_one,zero_div_one,narrow_one,narrow_zero]

theorem cand_probability (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (j : Fin 16) :
    probabilities rest (normalizedQuery rest Bool.true mem 0) (normalizedKey rest Bool.true mem 0)
      (0,j,PUnit.unit)=value16 nan16 := by
  let e := exponentials rest (scores rest (normalizedQuery rest Bool.true mem 0) (normalizedKey rest Bool.true mem 0))
  have lanes : (fun i : Fin 16=>(e (0,i,PUnit.unit)).2)=fun _=>nan32 := by
    funext i
    exact congrArg Prod.snd (cand_exp rest mem sample i)
  have folded := congrArg (fun f : Fin 16 → FP.Value .fp32=>value32
    ((List.finRange 16).foldl (fun a k=>FP.add .ieeeValue a (f k)) zero32)) lanes
  have sum : (List.finRange 16).foldl (fun a _=>FP.add .ieeeValue a nan32) zero32=nan32 := by decide +kernel
  have total := (sum_row rest p32 e 0).trans (folded.trans (congrArg value32 sum))
  have both := congrArg₂ ((profile rest).binary p32 .real .div) (cand_exp rest mem sample j) total
  refine (congrArg ((profile rest).cast none .real .bf16) both).trans ?_
  rw [div_word,div_nan,narrow_word,narrow_nan]

theorem output_word (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) :
    result rest mem 0 (normalizedQuery rest candidate mem 0) (normalizedKey rest candidate mem 0) focus=
      value16 (if candidate then nan16 else one16) := by
  let a := probabilities rest (normalizedQuery rest candidate mem 0) (normalizedKey rest candidate mem 0)
  let b := Generic.vValues mem 16 128 0
  let f := fun j : Fin 16=>if candidate then nan16 else probWord j
  have left (j : Fin 16) : a (0,j,PUnit.unit)=value16 (f j) := by
    cases candidate
    · exact orig_probability rest mem sample j
    · exact cand_probability rest mem sample j
  have right (j : Fin 16) : b (j,0,PUnit.unit)=value16 one16 := by
    simp only [b,Generic.vValues,sample.value,VeriTile.Triton.FP.LayerNormWelford.read_written]
  have k : dot rest a b (0,0,PUnit.unit)=value32 (wordDot 16 f (fun _=>one16)) :=
    ordered_words rest a b (0 : Fin 16) (0 : Fin 128) f (fun _=>one16) left right
  change (profile rest).cast none .fp32 .bf16 (dot rest a b (0,0,PUnit.unit))=_
  rw [k]
  have bits : FP.cast .bf16 .ieeeValue (wordDot 16 f (fun _=>one16))= (if candidate then nan16 else one16) := by
    cases candidate <;> decide +kernel
  exact congrArg value16 bits

#axiomsClean output_word
end
end VeriTile.Triton.FP.QKNormDimension

import bench.bug_detection.tasks.attn_qknorm_wrong_dim.Proofs.FP.Formula
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Profile

namespace VeriTile.Triton.FP.QKNormDimension
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph hiding nan16
open VeriTile.Triton.FP.LayerNormWelford (fromNatWord eps32 invEpsilon sum_zero)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

def queryWord (off : Nat) : FP.Value .bf16 := if off/2048=1 then nan16 else zero16

structure SampleMemory (mem : RegionName → Nat → Cell Carrier) : Prop where
  query : ∀ i, mem "q" i=Cell.mk .bf16 (value16 (queryWord i))
  key : ∀ i, mem "k" i=Cell.mk .bf16 (value16 zero16)
  value : ∀ i, mem "v" i=Cell.mk .bf16 (value16 one16)
  queryWeight : ∀ i, mem "qw" i=Cell.mk .real (value32 one32)
  keyWeight : ∀ i, mem "kw" i=Cell.mk .real (value32 one32)

private theorem widen_word (rest : Algebra Carrier) (a : FP.Value .bf16) :
    (profile rest).cast p32 .bf16 .real (value16 a)=value32 (FP.cast .fp32 .ieeeValue a) := rfl

theorem mul_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile rest).binary p32 .real .mul (value32 a) (value32 b)=value32 (FP.mul .ieeeValue a b) :=
  VeriTile.Triton.FP.LayerNormWelford.mul rest p32 a b

theorem add_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile rest).binary p32 .real .add (value32 a) (value32 b)=value32 (FP.add .ieeeValue a b) :=
  VeriTile.Triton.FP.LayerNormWelford.add rest p32 a b

theorem div_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (profile rest).binary p32 .real .div (value32 a) (value32 b)=value32 (FP.div .ieeeValue a b) :=
  VeriTile.Triton.FP.LayerNormWelford.div rest p32 a b

theorem narrow_word (rest : Algebra Carrier) (a : FP.Value .fp32) :
    (profile rest).cast none .real .bf16 (value32 a)=value16 (FP.cast .bf16 .ieeeValue a) :=
  VeriTile.Triton.FP.LayerNormWelford.narrow rest none a

theorem count_word (rest : Algebra Carrier) (candidate : Bool) :
    (profile rest).literal p32 .real (if candidate then (2048:ℝ) else 128)=
      value32 (fromNatWord (if candidate then 2048 else 128)) := by
  cases candidate
  · have integer : (profile rest).literal p32 .real 128=value32 (FP.Value.ofBits .fp32 0x43000000) := by
      change (Welford rest).literal p32 .real 128=_
      norm_num [Welford,VeriTile.Triton.FP.LayerNormWelford.model,model]
    have exactWord : (FP.Value.ofBits .fp32 0x43000000)=fromNatWord 128 := by decide +kernel
    exact integer.trans (congrArg value32 exactWord)
  · exact VeriTile.Triton.FP.LayerNormWelford.width_integer_literal rest p32

private theorem sum_hits_nan (words : List (FP.Value .fp32))
    (valid : ∀ a∈words, a=zero32∨a=nan32) (contains : nan32∈words) :
    words.foldl (FP.add .ieeeValue) zero32=nan32 := by
  induction words with
  | nil => simp at contains
  | cons word tail ih =>
      have head := valid word List.mem_cons_self
      rcases head with same | same
      · rw [same,List.foldl_cons,zero_add_zero]
        refine ih (fun a ha=>valid a (List.mem_cons_of_mem _ ha)) ?_
        rcases List.mem_cons.mp contains with equal|later
        · exact False.elim ((by decide +kernel : nan32≠zero32) (equal.trans same))
        · exact later
      · rw [same,List.foldl_cons,zero32 |> nan_add]
        exact fold_fixed _ _ _ (fun _ _=>add_nan _)

theorem all_query_words (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (row : Fin 16) (key : Fin 2048) :
    allQueries rest mem (row,key,PUnit.unit)=value32 (if key.val/128=1 then nan32 else zero32) := by
  have hi := row.isLt
  have index : (((key.val/128)*16+row.val)*128+key.val%128)/2048=key.val/128 := by omega
  simp only [allQueries,widen,sample.query,VeriTile.Triton.FP.LayerNormWelford.read_written,queryWord,index,widen_word]
  by_cases h : key.val/128=1 <;> simp only [h,if_true,if_false,widen_nan,widen_zero]

theorem current_query_zero (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (row : Fin 16) (lane : Fin 128) :
    loadedQuery rest mem 0 (row,lane,PUnit.unit)=value32 zero32 := by
  have hr := row.isLt
  have hl := lane.isLt
  have small : ¬((0*16+row.val)*128+lane.val)/2048=1 := by omega
  simp only [loadedQuery,widen,Generic.qValues,sample.query,VeriTile.Triton.FP.LayerNormWelford.read_written,
    queryWord,if_neg small,widen_word,widen_zero]

theorem current_key_zero (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head : Nat) (lane : Fin 128) (key : Fin 16) :
    loadedKey rest mem head (lane,key,PUnit.unit)=value32 zero32 := by
  simp only [loadedKey,widen,Generic.kValues,sample.key,VeriTile.Triton.FP.LayerNormWelford.read_written,widen_word,widen_zero]

theorem all_key_zero (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (lane : Fin 2048) (key : Fin 16) :
    allKeys rest mem (lane,key,PUnit.unit)=value32 zero32 := by
  simp only [allKeys,widen,sample.key,VeriTile.Triton.FP.LayerNormWelford.read_written,widen_word,widen_zero]

theorem sum_query_original (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (row : Fin 16) :
    queryTotal rest Bool.false mem 0 row=value32 zero32 := by
  let q := square rest (loadedQuery rest mem 0)
  have lanes : (fun j : Fin 128=>(q (row,j,PUnit.unit)).2)=fun _=>zero32 := by
    funext j
    simp only [q,square,current_query_zero rest mem sample,mul_word,product_zero]
    rfl
  have reduced := congrArg (fun f : Fin 128 → FP.Value .fp32 => value32
    ((List.finRange 128).foldl (fun a j=>FP.add .ieeeValue a (f j)) zero32)) lanes
  exact (sum_row rest p32 q row).trans (reduced.trans (congrArg value32 (sum_zero 128)))

theorem sum_query_candidate (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (row : Fin 16) :
    queryTotal rest Bool.true mem 0 row=value32 nan32 := by
  let q := square rest (allQueries rest mem)
  let word := fun j : Fin 2048=>if j.val/128=1 then nan32 else zero32
  have lanes : (fun j : Fin 2048=>(q (row,j,PUnit.unit)).2)=word := by
    funext j
    simp only [q,square,all_query_words rest mem sample,mul_word]
    change FP.mul .ieeeValue (word j) (word j)=word j
    by_cases h : j.val/128=1
    · simp only [word,h,if_true,mul_nan]
    · simp only [word,h,if_false,product_zero]
  have reduced := congrArg (fun f : Fin 2048 → FP.Value .fp32 => value32
    ((List.finRange 2048).foldl (fun a j=>FP.add .ieeeValue a (f j)) zero32)) lanes
  have folded : (List.finRange 2048).foldl (fun a j=>FP.add .ieeeValue a (word j)) zero32=nan32 := by
    rw [←List.foldl_map]
    apply sum_hits_nan
    · intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      by_cases h : j.val/128=1 <;> simp only [word,h,if_true,if_false,true_or,or_true]
    · apply List.mem_map.mpr
      exact ⟨128, List.mem_finRange _, by decide +kernel⟩
  exact (sum_row rest p32 q row).trans (reduced.trans (congrArg value32 folded))

theorem sum_cols (rest : Algebra Carrier) {m n : Nat} (data : Values Carrier .real [m,n]) (j : Fin n) :
    (profile rest).reduceSum p32 (shape:=[m,n]) 0 Bool.true data (0,j,PUnit.unit)=value32
      ((List.finRange m).foldl (fun a i=>FP.add .ieeeValue a (data (i,j,PUnit.unit)).2) zero32) := rfl

theorem sum_key (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head : Nat) (j : Fin 16) :
    keyTotal rest candidate mem head j=value32 zero32 := by
  cases candidate
  · let k := square rest (loadedKey rest mem head)
    have lanes : (fun i : Fin 128=>(k (i,j,PUnit.unit)).2)=fun _=>zero32 := by
      funext i
      simp only [k,square,current_key_zero rest mem sample head,mul_word,product_zero]
      rfl
    have reduced := congrArg (fun f : Fin 128 → FP.Value .fp32=>value32
      ((List.finRange 128).foldl (fun a i=>FP.add .ieeeValue a (f i)) zero32)) lanes
    exact (sum_cols rest k j).trans (reduced.trans (congrArg value32 (sum_zero 128)))
  · let k := square rest (allKeys rest mem)
    have lanes : (fun i : Fin 2048=>(k (i,j,PUnit.unit)).2)=fun _=>zero32 := by
      funext i
      simp only [k,square,all_key_zero rest mem sample,mul_word,product_zero]
      rfl
    have reduced := congrArg (fun f : Fin 2048 → FP.Value .fp32=>value32
      ((List.finRange 2048).foldl (fun a i=>FP.add .ieeeValue a (f i)) zero32)) lanes
    exact (sum_cols rest k j).trans (reduced.trans (congrArg value32 (sum_zero 2048)))

theorem finite_inverse (rest : Algebra Carrier) (candidate : Bool) :
    inverse rest (if candidate then 2048 else 128) (value32 zero32)=value32 invEpsilon := by
  have exactWord : FP.add .ieeeValue (FP.div .ieeeValue zero32 (fromNatWord (if candidate then 2048 else 128))) eps32=eps32 := by
    cases candidate <;> decide +kernel
  unfold inverse
  simp only [epsilon_literal,count_word,div_word,add_word,exactWord,eps_inverse]

theorem nonfinite_inverse (rest : Algebra Carrier) :
    inverse rest 2048 (value32 nan32)=value32 nan32 := by
  have exactWord : FP.add .ieeeValue (FP.div .ieeeValue nan32 (fromNatWord 2048)) eps32=nan32 := by decide +kernel
  unfold inverse
  have width : (profile rest).literal p32 .real 2048=value32 (fromNatWord 2048) := count_word rest Bool.true
  simp only [epsilon_literal,width,div_word,add_word,exactWord,nan_inverse]

theorem normalized_zero (rest : Algebra Carrier) :
    applyNorm rest (value32 zero32) (value32 invEpsilon) (value32 one32)=value16 zero16 := by
  have exactWord : FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (FP.mul .ieeeValue zero32 invEpsilon) one32)=zero16 := by decide +kernel
  simp only [applyNorm,mul_word,narrow_word,exactWord]

theorem normalized_nan (rest : Algebra Carrier) :
    applyNorm rest (value32 zero32) (value32 nan32) (value32 one32)=value16 nan16 := by
  simp only [applyNorm,mul_word,product_zero_nan,mul_nan,narrow_word,narrow_nan]

theorem query_norm_word (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (row : Fin 16) (lane : Fin 128) :
    normalizedQuery rest candidate mem 0 (row,lane,PUnit.unit)=value16 (if candidate then nan16 else zero16) := by
  have weight : loadedWeight rest "qw" mem lane=value32 one32 := by
    simp only [loadedWeight,sample.queryWeight,VeriTile.Triton.FP.LayerNormWelford.read_written]
    rfl
  unfold normalizedQuery
  dsimp only
  rw [current_query_zero rest mem sample,weight]
  cases candidate
  · rw [sum_query_original rest mem sample,finite_inverse]
    exact normalized_zero rest
  · rw [sum_query_candidate rest mem sample]
    exact congrArg (fun inv=>applyNorm rest (value32 zero32) inv (value32 one32))
      (nonfinite_inverse rest) |>.trans (normalized_nan rest)

theorem key_norm_word (rest : Algebra Carrier) (candidate : Bool) (mem : RegionName → Nat → Cell Carrier)
    (sample : SampleMemory mem) (head : Nat) (lane : Fin 128) (key : Fin 16) :
    normalizedKey rest candidate mem head (lane,key,PUnit.unit)=value16 zero16 := by
  have weight : loadedWeight rest "kw" mem lane=value32 one32 := by
    simp only [loadedWeight,sample.keyWeight,VeriTile.Triton.FP.LayerNormWelford.read_written]
    rfl
  unfold normalizedKey
  dsimp only
  rw [current_key_zero rest mem sample,sum_key rest candidate mem sample,finite_inverse,weight]
  exact normalized_zero rest

#axiomsClean query_norm_word
#axiomsClean key_norm_word
end
end VeriTile.Triton.FP.QKNormDimension

import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.Words
import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.OriginalSafety
namespace VeriTile.Triton.FP.KVCacheDecode
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_kv_cache_decode.FPWitness
open VeriTile.Triton.FP.TEMlaPair (queryWord oneBF largeSum positive32 old_score_word)
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 18000000

abbrev kSource (s : State Carrier) := Generic.kValues s.mem 32 128 0
abbrev qSource (s : State Carrier) := Generic.qValues s.mem 32 128 0
abbrev valueSource (s : State Carrier) := Generic.vValues s.mem 32 128 0

theorem input_q (i : Fin 128) : qSource initial ((0 : Fin 32),i,PUnit.unit)=value16 (queryWord i.val) := by
  simp only [qSource,Generic.qValues,Fin.val_zero,Nat.zero_mul,Nat.zero_add,q_at,qWord,Nat.mod_eq_of_lt i.isLt]

theorem input_k (k : Fin 32) (i : Fin 128) :
    kSource initial (i,k,PUnit.unit)=value16 (if k.val=0 then zero16 else oneBF) := by
  simp only [kSource,Generic.kValues,Nat.zero_mul,Nat.zero_add,k_at,kWord,one_is_one]
  have order : (k.val*128+i.val)/128%32=k.val := by
    have hi:=i.isLt
    have hk:=k.isLt
    omega
  rw [order]

theorem dot_first_row (rest : Algebra Carrier) (k : Fin 32) :
    dotOracle rest (qSource initial) (kSource initial) ((0 : Fin 32),k,PUnit.unit)=
      value32 (if k.val=0 then zero32 else largeSum) := by
  have trace := ordered_words rest (qSource initial) (kSource initial) 0 k
    (fun i=>queryWord i.val) (fun _=>if k.val=0 then zero16 else oneBF)
    input_q (input_k k)
  refine trace.trans (congrArg value32 ?_)
  by_cases same : k.val=0
  · simpa only [same,if_true] using qk_visible
  · simpa only [same,if_false] using qk_future

def originalScore (k : Nat) : FP.Value .fp32 := if k=0 then zero32 else nan32

theorem original_score_words (rest : Algebra Carrier) (k : Fin 32) :
    Generic.scores (model rest) (dotOracle rest) (dot_support rest) Bool.false initial.mem 32 128 0
      ((0 : Fin 32),k,PUnit.unit)=value32 (originalScore k.val) := by
  have scaleSame :
      Generic.scale (model rest) (dotOracle rest) (dot_support rest)=scale rest := rfl
  have witness := dot_first_row rest k
  change dotOracle rest (Generic.qValues initial.mem 32 128 0) (Generic.kValues initial.mem 32 128 0)
      ((0 : Fin 32),k,PUnit.unit)=_ at witness
  simp only [Generic.scores,Generic.dotValues,scaleSame,scale_exact,cast_real,cast_dot,cast_widen,
    add_value,mul_value,Bool.false_eq_true,if_false,Fin.val_zero]
  rw [witness]
  have active : (0<k.val) ↔ k.val≠0 := Nat.pos_iff_ne_zero
  by_cases first : k.val=0
  · simp only [first,if_true,Nat.lt_irrefl,if_false,literal_zero,narrow_zero,widen_zero,
      scale_product_zero,value32_second,value16_first,zero_add_zero,originalScore]
  · have later : 0<k.val := Nat.pos_of_ne_zero first
    simp only [if_neg first,if_pos later,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.neg_inf,
      value32_second,value16_first,old_score_word.1,old_score_word.2.1,future_key_masked.1,future_key_masked.2]
    exact congrArg value32 (by simp [originalScore,first])

theorem original_maximum :
    (List.finRange 32).foldl (fun a j=>FP.MaximumExact.maximumValue a (originalScore j.val)) inf32=zero32 := by
  rw [show (32 : Nat)=31+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  change ((List.finRange 31).map Fin.succ).foldl
    (fun a j=>FP.MaximumExact.maximumValue a (originalScore j.val))
    (FP.MaximumExact.maximumValue inf32 zero32)=zero32
  rw [max_inf_zero]
  apply fold_fixed
  intro j present
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
  have n : i.succ.val≠0 := by simp
  simp only [originalScore,n,if_false,max_zero_nan]

def originalExpWord (k : Nat) : FP.Value .fp32 := if k=0 then one32 else nan32

theorem original_exponential (rest : Algebra Carrier) (k : Nat) :
    (model rest).unary (some .fp32) .exp
      ((model rest).binary (some .fp32) .real .sub (value32 (originalScore k)) (value32 zero32))=
      value32 (originalExpWord k) := by
  rw [sub_value,exp_value]
  by_cases first : k=0
  · simp only [originalScore,originalExpWord,first,if_true,value32_second,zero_sub_zero,exp_zero]
  · simp only [originalScore,originalExpWord,first,if_false,value32_second,zero_case_gradient,exp_nan]

theorem original_denominator :
    (List.finRange 32).foldl (fun a j=>FP.add .ieeeValue a (originalExpWord j.val)) zero32=nan32 := by
  rw [show (32 : Nat)=31+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  change ((List.finRange 31).map Fin.succ).foldl (fun a j=>FP.add .ieeeValue a (originalExpWord j.val))
      (FP.add .ieeeValue zero32 one32)=nan32
  rw [zero_add_one]
  simp only [List.foldl_map,Function.comp_apply]
  rw [show (31 : Nat)=30+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  change ((List.finRange 30).map Fin.succ).foldl (fun a j=>FP.add .ieeeValue a (originalExpWord j.succ.val))
      (FP.add .ieeeValue one32 nan32)=nan32
  rw [nan_add]
  apply fold_fixed
  intro j present
  exact add_nan _

theorem original_prob_word (rest : Algebra Carrier) (k : Fin 32) :
    Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) Bool.false initial.mem 32 128 0
      ((0 : Fin 32),k,PUnit.unit)=value16 nan16 := by
  let S := Generic.scores (model rest) (dotOracle rest) (dot_support rest) Bool.false initial.mem 32 128 0
  let E : Values Carrier .real [32,32] :=
    fun i=>(model rest).unary (some .fp32) .exp ((model rest).binary (some .fp32) .real .sub (S i)
      ((model rest).reduceMax (some .fp32) (shape:=[32,32]) 1 Bool.true S (i.1,0,PUnit.unit)))
  have peak : (model rest).reduceMax (some .fp32) (shape:=[32,32]) 1 Bool.true S
      ((0 : Fin 32),0,PUnit.unit)=value32 zero32 := by
    rw [maximum_row]
    have same : (fun acc (j : Fin 32)=>FP.MaximumExact.maximumValue acc (S (0,j,PUnit.unit)).2)=
        (fun acc j=>FP.MaximumExact.maximumValue acc (originalScore j.val)) := by
      funext acc j
      exact congrArg (FP.MaximumExact.maximumValue acc)
        (congrArg Prod.snd (original_score_words rest j))
    rw [same,original_maximum]
  have exp (j : Fin 32) : E (0,j,PUnit.unit)=value32 (originalExpWord j.val) := by
    have q : S (0,j,PUnit.unit)=value32 (originalScore j.val) := original_score_words rest j
    change (model rest).unary (some .fp32) .exp ((model rest).binary (some .fp32) .real .sub
      (S (0,j,PUnit.unit)) ((model rest).reduceMax (some .fp32) (shape:=[32,32]) 1 Bool.true S
        ((0 : Fin 32),0,PUnit.unit)))=_
    rw [q,peak,original_exponential]
  have total : (model rest).reduceSum (some .fp32) (shape:=[32,32]) 1 Bool.true E
      ((0 : Fin 32),0,PUnit.unit)=value32 nan32 := by
    rw [sum_row]
    have same : (fun acc (j : Fin 32)=>FP.add .ieeeValue acc (E (0,j,PUnit.unit)).2)=
        (fun acc j=>FP.add .ieeeValue acc (originalExpWord j.val)) := by
      funext acc j
      exact congrArg (FP.add .ieeeValue acc) (congrArg Prod.snd (exp j))
    rw [same,original_denominator]
  change (model rest).cast none .real .bf16
    ((model rest).binary (some .fp32) .real .div (E (0,k,PUnit.unit))
      ((model rest).reduceSum (some .fp32) (shape:=[32,32]) 1 Bool.true E (0,0,PUnit.unit)))=_
  rw [exp,total,div_value,cast_narrow]
  simp only [value32_second,div_nan,narrow_nan]

private theorem output_dot_nan (n : Nat) :
    wordDot (n+1) (fun _=>nan16) (fun _=>one16)=nan32 := by
  have h : FP.mul .ieeeValue nan32 one32=nan32 := mul_nan one32
  simp only [wordDot,widen_nan,widen_one,h]
  rw [List.finRange_succ_eq_map,List.foldl_cons,nan_add]
  apply fold_fixed
  intro j present
  exact add_nan _

theorem original_final_word (rest : Algebra Carrier) :
    Generic.resultValues (model rest) (@dotOracle rest) (dot_support rest) Bool.false initial.mem 32 128 0
        (⟨0,Nat.zero_lt_succ 31⟩,⟨0,Nat.zero_lt_succ 127⟩,PUnit.unit)=value16 nan16 := by
  let A := Generic.probabilities (model rest) (dotOracle rest) (dot_support rest) Bool.false initial.mem 32 128 0
  let B := valueSource initial
  have dot := ordered_words rest A B (0 : Fin 32) (0 : Fin 128) (fun _=>nan16) (fun _=>one16)
    (original_prob_word rest) (fun k=>v_at _)
  change (model rest).cast none .fp32 .bf16 (dotOracle rest A B (0,0,PUnit.unit))=_
  change dotOracle rest A B (0,0,PUnit.unit)=_ at dot
  rw [dot,output_dot_nan 31,cast_dot]
  exact congrArg value16 narrow_nan

#axiomsClean original_score_words
#axiomsClean original_prob_word
#axiomsClean original_final_word
end
end VeriTile.Triton.FP.KVCacheDecode

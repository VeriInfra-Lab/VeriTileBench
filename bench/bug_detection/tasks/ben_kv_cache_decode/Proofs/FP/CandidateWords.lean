import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.CandidateMemory
import bench.bug_detection.tasks.ben_kv_cache_decode.Proofs.FP.Words
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows
namespace VeriTile.Triton.FP.KVCacheDecode
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_kv_cache_decode.FPWitness
open VeriTile.Triton.FP.TEMlaPair (queryWord)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

theorem decode_single_score (rest : Algebra Carrier) :
    decodeScores (model rest) (dotOracle rest) initial.mem 0 1 128 0 (0,0,PUnit.unit)=value32 zero32 := by
  let a := decodeQ initial.mem 0 128 0
  let b := decodeK initial.mem 1 128 0
  have q (i : Fin 128) : a (0,i,PUnit.unit)=value16 (queryWord i.val) := by
    change (initial.mem "q" (0+i.val)).read .bf16=_
    simp only [Nat.zero_add,q_at,qWord,Nat.mod_eq_of_lt i.isLt]
  have k (i : Fin 128) : b (i,0,PUnit.unit)=value16 zero16 := by
    change (initial.mem "k" (0+i.val)).read .bf16=_
    have inner : i.val / 128=0 := Nat.div_eq_of_lt i.isLt
    simp [k_at,kWord,inner]
  have raw := ordered_words rest a b (0 : Fin 1) (0 : Fin 1) (fun i=>queryWord i.val) (fun _=>zero16) q k
  change dotOracle rest a b (0,0,PUnit.unit)=_ at raw
  have scaleWordExact : setupScale (model rest)=value32 scaleWord := scale_exact rest
  change (model rest).binary (some .fp32) .real .mul
    ((model rest).cast (some .fp32) .bf16 .real ((model rest).cast (some .fp32) .fp32 .bf16
      (dotOracle rest a b (0,0,PUnit.unit)))) (setupScale (model rest))=_
  rw [raw,qk_visible,scaleWordExact,cast_dot,cast_widen,mul_value]
  simp only [value16_first,value32_second,narrow_zero,widen_zero,scale_product_zero]

theorem decode_single_probability (rest : Algebra Carrier) :
    decodeProb (model rest) (dotOracle rest) initial.mem 0 1 128 0 (0,0,PUnit.unit)=value16 one16 := by
  let scores := decodeScores (model rest) (dotOracle rest) initial.mem 0 1 128 0
  let weights : Values Carrier .real [1,1] := fun i=>
    (model rest).unary (some .fp32) .exp ((model rest).binary (some .fp32) .real .sub (scores (0,i.2.1,PUnit.unit))
      ((model rest).reduceMax (some .fp32) (shape:=[1,1]) 1 Bool.true scores (0,0,PUnit.unit)))
  have score : scores (0,0,PUnit.unit)=value32 zero32 := decode_single_score rest
  have peak : (model rest).reduceMax (some .fp32) (shape:=[1,1]) 1 Bool.true scores
      ((0 : Fin 1),0,PUnit.unit)=value32 zero32 := by
    rw [maximum_row]
    change value32 (FP.MaximumExact.maximumValue inf32 (scores (0,0,PUnit.unit)).2)=_
    rw [score]
    exact congrArg value32 max_inf_zero
  have weight : weights (0,0,PUnit.unit)=value32 one32 := by
    change (model rest).unary (some .fp32) .exp ((model rest).binary (some .fp32) .real .sub (scores (0,0,PUnit.unit))
      ((model rest).reduceMax (some .fp32) (shape:=[1,1]) 1 Bool.true scores ((0 : Fin 1),0,PUnit.unit)))=_
    rw [score,peak,sub_value,exp_value]
    simp only [value32_second,zero_sub_zero,exp_zero]
  have total : (model rest).reduceSum (some .fp32) (shape:=[1,1]) 1 Bool.true weights
      ((0 : Fin 1),0,PUnit.unit)=value32 one32 := by
    rw [sum_row]
    change value32 (FP.add .ieeeValue zero32 (weights (0,0,PUnit.unit)).2)=_
    rw [weight]
    exact congrArg value32 zero_add_one
  change (model rest).cast none .real .bf16 ((model rest).binary (some .fp32) .real .div
    (weights (0,0,PUnit.unit))
    ((model rest).reduceSum (some .fp32) (shape:=[1,1]) 1 Bool.true weights ((0 : Fin 1),0,PUnit.unit)))=_
  rw [weight,total,div_value,cast_narrow]
  simp only [value32_second,one_div_one,narrow_one]

theorem decode_first_output (rest : Algebra Carrier) :
    decodeResult (model rest) (dotOracle rest) initial.mem 0 1 128 0 (0,(0 : Fin 128),PUnit.unit)=value16 one16 := by
  let a := decodeProb (model rest) (dotOracle rest) initial.mem 0 1 128 0
  let b := decodeV initial.mem 1 128 0
  have prob (i : Fin 1) : a (0,i,PUnit.unit)=value16 one16 := by
    have same : i=0 := Fin.eq_zero i
    rw [same]
    exact decode_single_probability rest
  have values (i : Fin 1) : b (i,0,PUnit.unit)=value16 one16 := v_at _
  have dot := ordered_words rest a b (0 : Fin 1) (0 : Fin 128) (fun _=>one16) (fun _=>one16) prob values
  change dotOracle rest a b (0,0,PUnit.unit)=_ at dot
  have oneWord : wordDot 1 (fun _=>one16) (fun _=>one16)=one32 := by decide +kernel
  change (model rest).cast none .fp32 .bf16 (dotOracle rest a b (0,0,PUnit.unit))=_
  rw [dot,oneWord,cast_dot]
  exact congrArg value16 narrow_one

#axiomsClean decode_single_score
#axiomsClean decode_single_probability
#axiomsClean decode_first_output
end
end VeriTile.Triton.FP.KVCacheDecode

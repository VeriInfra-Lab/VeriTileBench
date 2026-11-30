import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.Numerics
import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.GenericFrames

namespace VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def qPayload (off : Nat) : FP.Value .bf16 := if off%128=0 then one16 else zero16
def kPayload (off : Nat) : FP.Value .bf16 := if off/128%16=1 ∧ off%128=0 then one16 else zero16
def vPayload (off : Nat) : FP.Value .bf16 := if off/128%16=0 then one16 else zero16

def witnessState : State Carrier where
  mem := fun q off => Cell.mk .bf16 (value16
    (if q="q" then qPayload off else if q="k" then kPayload off else if q="v" then vPayload off else zero16))
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def qWord (k : Fin 128) : FP.Value .bf16 := if k.val=0 then one16 else zero16
def kWord (j : Fin 16) (k : Fin 128) : FP.Value .bf16 := if j.val=1 ∧ k.val=0 then one16 else zero16
def projectedWord (j : Fin 16) : FP.Value .fp32 := if j.val=1 then one32 else zero32

theorem q_word (r : Fin 16) (k : Fin 128) :
    (witnessState.mem "q" (r.val*128+k.val)).read .bf16 = value16 (qWord k) := by
  have rem : (r.val*128+k.val)%128 = k.val := by omega
  simp [witnessState,Cell.read_same,qPayload,qWord,rem]

theorem k_word (j : Fin 16) (k : Fin 128) :
    (witnessState.mem "k" (j.val*128+k.val)).read .bf16 = value16 (kWord j k) := by
  have rem : (j.val*128+k.val)%128 = k.val := by omega
  have row : (j.val*128+k.val)/128%16 = j.val := by omega
  simp [witnessState,Cell.read_same,kPayload,kWord,rem,row]

theorem v_word (j : Fin 16) (k : Fin 128) :
    (witnessState.mem "v" (j.val*128+k.val)).read .bf16 = value16 (valueWord j) := by
  have row : (j.val*128+k.val)/128%16 = j.val := by omega
  simp [witnessState,Cell.read_same,vPayload,valueWord,row]

theorem sparse_projection (j : Fin 16) : wordDot 128 qWord (kWord j) = projectedWord j := by
  by_cases one : j.val=1
  · have j1 : j=(1 : Fin 16) := Fin.ext one
    subst j
    decide +kernel
  · have values : kWord j=(fun _=>zero16) := by
      funext k
      simp [kWord,one]
    rw [values,show projectedWord j=zero32 by simp [projectedWord,one]]
    decide +kernel

theorem qk_dot (rest : Algebra Carrier) (j : Fin 16) :
    dotOracle rest (Generic.qValues witnessState.mem 16 128 0) (Generic.kValues witnessState.mem 16 128 0)
      ((1 : Fin 16),j,PUnit.unit)=value32 (projectedWord j) := by
  let q := Generic.qValues witnessState.mem 16 128 0
  let k := Generic.kValues witnessState.mem 16 128 0
  have left (i : Fin 128) : q ((1 : Fin 16),i,PUnit.unit)=value16 (qWord i) := by
    simpa only [q,Generic.qValues,Nat.zero_mul,Nat.zero_add] using q_word (1 : Fin 16) i
  have right (i : Fin 128) : k (i,j,PUnit.unit)=value16 (kWord j i) := by
    simpa only [k,Generic.kValues,Nat.zero_mul,Nat.zero_add] using k_word j i
  have graph:=ordered_words rest q k (1 : Fin 16) j qWord (kWord j) left right
  exact graph.trans (congrArg value32 (sparse_projection j))

theorem value16_first (x : FP.Value .bf16) : (value16 x).1=x := rfl
theorem profile_neg_inf (rest : Algebra Carrier) : (profile rest).negInf=value32 inf32 := rfl
theorem profile_zero (rest : Algebra Carrier) :
    (profile rest).literal (some .fp32) .real 0=value32 zero32 := by
  simp only [profile,show (0 : ℝ) ≠ 112 by norm_num,if_false]
  exact VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.literal_zero rest (some .fp32)

theorem profile_mul (rest : Algebra Carrier) (a b : Carrier) :
    (profile rest).binary (some .fp32) .real .mul a b=value32 (FP.mul .ieeeValue a.2 b.2) := by
  simp only [profile,show Binary.mul ≠ Binary.pow by decide,false_and,if_false,mul_value]

theorem profile_add (rest : Algebra Carrier) (a b : Carrier) :
    (profile rest).binary (some .fp32) .real .add a b=value32 (FP.add .ieeeValue a.2 b.2) := by
  simp only [profile,show Binary.add ≠ Binary.pow by decide,false_and,if_false,add_value]

theorem score_arithmetic (useCandidateScale : Bool) (j : Fin 16) :
    FP.add .ieeeValue
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (projectedWord j))) (scaleWord useCandidateScale))
      (if 1<j.val then inf32 else zero32)=scoreWord useCandidateScale j := by
  cases useCandidateScale <;> by_cases atZero : j.val=0 <;> by_cases atOne : j.val=1 <;> by_cases masked : 1<j.val
  all_goals try omega
  all_goals simp only [projectedWord,scoreWord,scaleWord,atZero,atOne,masked,Bool.false_eq_true,
    ↓reduceIte,one_ne_zero]
  all_goals decide +kernel

theorem scores_at (rest : Algebra Carrier) (useCandidateScale : Bool) (j : Fin 16) :
    Generic.scores (profile rest) (dotOracle rest) (dot_support rest) useCandidateScale witnessState.mem 16 128 0
      ((1 : Fin 16),j,PUnit.unit)=value32 (scoreWord useCandidateScale j) := by
  let M := profile rest
  have castOuter (a : Carrier) : M.cast (some .fp32) .real .real a=a := rfl
  have castDot (a : Carrier) : M.cast none .fp32 .bf16 a=value16 (FP.cast .bf16 .ieeeValue a.2) := rfl
  have castWide (a : Carrier) : M.cast (some .fp32) .bf16 .real a=value32 (FP.cast .fp32 .ieeeValue a.1) := rfl
  dsimp only [M] at castOuter castDot castWide
  simp only [Generic.scores,Generic.dotValues,qk_dot,castOuter,castDot,castWide,profile_mul,
    profile_add,value16_first,value32_second,scale_at,profile_zero,profile_neg_inf]
  have mask :
      (if (1 : Fin 16).val<j.val then value32 inf32 else value32 zero32).2 =
        if 1<j.val then inf32 else zero32 := by
    by_cases h : 1<j.val <;> simp only [Fin.val_one,h,↓reduceIte,value32_second]
  have projection := congrArg Prod.snd (qk_dot rest j)
  rw [mask, projection, value32_second]
  exact congrArg value32 (score_arithmetic useCandidateScale j)

#axiomsClean q_word
#axiomsClean k_word
#axiomsClean v_word
#axiomsClean sparse_projection
#axiomsClean qk_dot
#axiomsClean score_arithmetic
#axiomsClean scores_at
end
end VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph

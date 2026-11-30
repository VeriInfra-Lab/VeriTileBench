import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Model
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.RowWords

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

abbrev negInf16 := FP.Value.infinity .bf16 Bool.true
abbrev negativeFive := FP.Value.ofBits .bf16 0xc0a0
abbrev negativeFive32 := FP.Value.ofBits .fp32 0xc0a00000

def firstSecond {α : Type} (a b tail : α) (j : Nat) :=
  if j=0 then a else if j=1 then b else tail

def scoreOriginal := firstSecond lowScore zero32 FP.FiniteMaskAttention.originalMask
def scoreCandidate := firstSecond (FP.Value.ofBits .bf16 0xbee2) zero16 negInf16
def expOriginal := firstSecond lowExp one32 zero32
def expCandidate := firstSecond (FP.Value.ofBits .bf16 0x3f25) one16 zero16

def originalTotal := FP.Value.ofBits .fp32 0x3fd25221
def candidateTotal := FP.Value.ofBits .bf16 0x3fd2

def denominatorOriginal (col : Nat) := FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (expOriginal col) originalTotal)
def denominatorCandidate (col : Nat) := FP.cast .bf16 .ieeeValue
  (FP.div .ieeeValue (FP.cast .fp32 .ieeeValue (expCandidate col)) (FP.cast .fp32 .ieeeValue candidateTotal))
def pWord (candidate : Bool) (col : Nat) := if candidate then denominatorCandidate col else denominatorOriginal col

def result16 (candidate : Bool) := if candidate then FP.Value.ofBits .bf16 0x3ec9 else FP.Value.ofBits .bf16 0x3ec8
def result32 (candidate : Bool) := FP.cast .fp32 .ieeeValue (result16 candidate)

def inputQ (col : Nat) := if col=0 then one16 else zero16
def inputK (seq off : Nat) := if off%(seq*128)=0 then negativeFive else zero16
def inputV (seq off : Nat) := if off%(seq*128)=0 then one16 else zero16
def sparseV (col : Nat) := if col=0 then one16 else zero16

theorem fold_two {α β : Type} (n : Nat) (op : α → β → α) (seed final : α)
    (a b tail : β) (firstTwo : op (op seed a) b=final) (remaining : op final tail=final) :
    (List.finRange (n+2)).foldl (fun acc k=>op acc (firstSecond a b tail k.val)) seed=final := by
  rw [FP.FiniteMaskAttention.finRange_two,List.foldl_cons,List.foldl_cons]
  change ((List.finRange n).map (fun (i:Fin n) => i.succ.succ)).foldl
    (fun acc k=>op acc (firstSecond a b tail k.val)) (op (op seed a) b)=_
  rw [firstTwo]
  apply fold_fixed
  intro j hj
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hj
  have notZero : u.succ.succ.val≠0 := by simp
  have notOne : u.succ.succ.val≠1 := by simp
  simpa only [firstSecond,if_neg notZero,if_neg notOne] using remaining

theorem max_left (n : Nat) :
    (List.finRange (n+2)).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (scoreOriginal j.val)) inf32=zero32 :=
  fold_two n _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

def scoreCandidate32 := firstSecond lowScore zero32 inf32

theorem score_candidate_widens (col : Nat) :
    FP.cast .fp32 .ieeeValue (scoreCandidate col)=scoreCandidate32 col := by
  unfold scoreCandidate scoreCandidate32 firstSecond
  split
  · decide +kernel
  · split <;> decide +kernel

theorem max_right (n : Nat) :
    (List.finRange (n+2)).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (scoreCandidate32 j.val)) inf32=zero32 :=
  fold_two n _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem sum_left (n : Nat) :
    (List.finRange (n+2)).foldl (fun acc j=>FP.add .ieeeValue acc (expOriginal j.val)) zero32=originalTotal :=
  fold_two n _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem sum_right (n : Nat) :
    (List.finRange (n+2)).foldl (fun acc j=>FP.add .ieeeValue acc (expCandidate j.val)) zero16=candidateTotal :=
  fold_two n _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem exp_low (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).unary p .exp (value32 lowScore)=value32 lowExp := by
  change (if lowScore=lowScore then value32 lowExp else (finiteProfile rest).unary p .exp (value32 lowScore))=_
  rw [if_pos rfl]

theorem exp_zero_model (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 zero32)=value32 one32 := by
  have different : zero32≠lowScore := by decide +kernel
  change (if zero32=lowScore then value32 lowExp else
    (finiteProfile rest).unary (some .fp32) .exp (value32 zero32))=_
  rw [if_neg different]
  exact FP.FiniteMaskAttention.exp_zero_word rest

theorem exp_mask_model (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 FP.FiniteMaskAttention.originalMask)=value32 zero32 := by
  have different : FP.FiniteMaskAttention.originalMask≠lowScore := by decide +kernel
  change (if FP.FiniteMaskAttention.originalMask=lowScore then value32 lowExp else
    (finiteProfile rest).unary (some .fp32) .exp (value32 FP.FiniteMaskAttention.originalMask))=_
  rw [if_neg different]
  exact FP.FiniteMaskAttention.exp_underflow rest FP.FiniteMaskAttention.originalMask (Or.inl rfl)

theorem exp_inf_model (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 inf32)=value32 zero32 := by
  have different : inf32≠lowScore := by decide +kernel
  have noOther : ¬ (inf32=FP.FiniteMaskAttention.originalMask ∨ inf32=FP.FiniteMaskAttention.candidateShifted) := by decide +kernel
  change (if inf32=lowScore then value32 lowExp else if inf32=FP.FiniteMaskAttention.originalMask ∨
    inf32=FP.FiniteMaskAttention.candidateShifted then value32 zero32 else
    value32 (FP.ExponentialExact.tlExp (expResidual rest) inf32))=_
  rw [if_neg different,if_neg noOther,exp_inf]

theorem qk_dot_word (width : Nat) (firstCol : Bool) :
    wordDot (width+1) (fun k=>inputQ k.val)
      (fun k=>if k.val=0 ∧ firstCol then negativeFive else zero16) =
      (if firstCol then negativeFive32 else zero32) := by
  unfold wordDot
  rw [List.finRange_succ,List.foldl_cons]
  simp only [Fin.val_zero,true_and,inputQ,if_true]
  change ((List.finRange width).map Fin.succ).foldl
    (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (inputQ k.val)) (FP.cast .fp32 .ieeeValue (if k.val=0 ∧ firstCol then negativeFive else zero16))))
    (FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16)
      (FP.cast .fp32 .ieeeValue (if firstCol then negativeFive else zero16))))=_
  have seed : FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16)
      (FP.cast .fp32 .ieeeValue (if firstCol then negativeFive else zero16)))=
      (if firstCol then negativeFive32 else zero32) := by cases firstCol <;> decide +kernel
  rw [seed]
  apply fold_fixed
  intro k hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  have h : i.succ.val≠0 := by simp
  simp only [inputQ,h,false_and,if_false,widen_zero,product_zero]
  cases firstCol <;> decide +kernel

theorem output_sum (n : Nat) (candidate : Bool) :
    wordDot (n+2) (fun j=>pWord candidate j.val) (fun j=>sparseV j.val)=result32 candidate := by
  unfold wordDot
  rw [List.finRange_succ (n:=n+1),List.foldl_cons]
  change ((List.finRange (n+1)).map Fin.succ).foldl
    (fun acc j=>FP.add .ieeeValue acc
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (pWord candidate j.val))
        (FP.cast .fp32 .ieeeValue (sparseV j.val))))
    (FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (pWord candidate 0))
      (FP.cast .fp32 .ieeeValue one16)))=_
  have seed : FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (pWord candidate 0))
      (FP.cast .fp32 .ieeeValue one16))=result32 candidate := by cases candidate <;> decide +kernel
  rw [seed]
  apply fold_fixed
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  have h : i.succ.val≠0 := by simp
  simp only [sparseV,if_neg h]
  cases candidate <;> by_cases second : i.succ.val=1 <;>
    simp only [pWord,denominatorOriginal,denominatorCandidate,expOriginal,expCandidate,firstSecond,
      if_neg h,second,if_true,if_false,Bool.false_eq_true] <;> decide +kernel

theorem result_narrow (candidate : Bool) :
    FP.cast .bf16 .ieeeValue (result32 candidate)=result16 candidate := by cases candidate <;> decide +kernel

#axiomsClean max_left
#axiomsClean max_right
#axiomsClean sum_left
#axiomsClean sum_right
#axiomsClean qk_dot_word
#axiomsClean output_sum
end
end VeriTile.Triton.FP.BF16AttentionSoftmax

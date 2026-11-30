import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Model
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords

namespace VeriTile.Triton.FP.ScaleInGemm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32 zero16 zero32 one16 one32 inf32 scaleWord expResidual exp_inf exp_zero
   fold_fixed wordDot widen_zero product_zero zero_add_zero)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def q16 := FP.Value.ofBits .bf16 0x3e00
def k16 := FP.Value.ofBits .bf16 0xc1d0
def qBefore := FP.mul .ieeeValue q16 (FP.cast .bf16 .ieeeValue scaleWord)
def rawQ (candidate : Bool) := if candidate then qBefore else q16
def inputQ (candidate : Bool) (col : Nat) := if col=0 then rawQ candidate else zero16
def inputK (seq off : Nat) := if off%(seq*128)=0 then k16 else zero16
def inputV (seq off : Nat) := if off%(seq*128)=0 then one16 else zero16
def sparseV (col : Nat) := if col=0 then one16 else zero16

def dotFirst (candidate : Bool) := FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (rawQ candidate)) (FP.cast .fp32 .ieeeValue k16)
def rawDot (candidate : Bool) (col : Nat) := if col=0 then dotFirst candidate else zero32

def lowScore (candidate : Bool) := if candidate then beforeScore else afterScore
def lowExp (candidate : Bool) := if candidate then beforeExp else afterExp

def firstSecond {α : Type} (a b tail : α) (j : Nat) :=
  if j=0 then a else if j=1 then b else tail

def scoreWord (candidate : Bool) := firstSecond (lowScore candidate) zero32 inf32
def expWord (candidate : Bool) := firstSecond (lowExp candidate) one32 zero32
def totalWord (candidate : Bool) := FP.add .ieeeValue (lowExp candidate) one32
def pWord (candidate : Bool) (col : Nat) :=
  FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (expWord candidate col) (totalWord candidate))

def result16 (candidate : Bool) := if candidate then FP.Value.ofBits .bf16 0x3edc else FP.Value.ofBits .bf16 0x3edb
def result32 (candidate : Bool) := FP.cast .fp32 .ieeeValue (result16 candidate)

theorem finRange_two (n : Nat) :
    List.finRange (n+2) = 0 :: (Fin.succ (0 : Fin (n+1))) ::
      (List.finRange n).map (fun i => i.succ.succ) := by
  rw [List.finRange_succ (n:=n+1),List.finRange_succ (n:=n)]
  simp only [List.map_cons,List.map_map,Function.comp_def]

theorem fold_two {α β : Type} (n : Nat) (op : α → β → α) (seed final : α)
    (a b tail : β) (firstTwo : op (op seed a) b=final) (remaining : op final tail=final) :
    (List.finRange (n+2)).foldl (fun acc k=>op acc (firstSecond a b tail k.val)) seed=final := by
  rw [finRange_two,List.foldl_cons,List.foldl_cons]
  change ((List.finRange n).map (fun (i:Fin n) => i.succ.succ)).foldl
    (fun acc k=>op acc (firstSecond a b tail k.val)) (op (op seed a) b)=_
  rw [firstTwo]
  apply fold_fixed
  intro j hj
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hj
  have notZero : u.succ.succ.val≠0 := by simp
  have notOne : u.succ.succ.val≠1 := by simp
  simpa only [firstSecond,if_neg notZero,if_neg notOne] using remaining

theorem row_max (n : Nat) (candidate : Bool) :
    (List.finRange (n+2)).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (scoreWord candidate j.val)) inf32=zero32 := by
  cases candidate <;> exact fold_two n _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem row_sum (n : Nat) (candidate : Bool) :
    (List.finRange (n+2)).foldl (fun acc j=>FP.add .ieeeValue acc (expWord candidate j.val)) zero32=totalWord candidate := by
  cases candidate <;> exact fold_two n _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem exp_low (rest : Algebra Carrier) (candidate : Bool) :
    (model rest).unary (some .fp32) .exp (value32 (lowScore candidate))=value32 (lowExp candidate) := by
  cases candidate
  · change (if afterScore=afterScore then value32 afterExp else
      if afterScore=beforeScore then value32 beforeExp else (base rest).unary (some .fp32) .exp (value32 afterScore))=_
    rw [if_pos rfl]
    rfl
  · change (if beforeScore=afterScore then value32 afterExp else
      if beforeScore=beforeScore then value32 beforeExp else (base rest).unary (some .fp32) .exp (value32 beforeScore))=_
    rw [if_neg (by decide +kernel : beforeScore≠afterScore),if_pos rfl]
    rfl

theorem exp_zero_model (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 zero32)=value32 one32 := by
  change (if zero32=afterScore then value32 afterExp else if zero32=beforeScore then value32 beforeExp else
    value32 (FP.ExponentialExact.tlExp (expResidual rest) zero32))=_
  rw [if_neg (by decide +kernel : zero32≠afterScore),if_neg (by decide +kernel : zero32≠beforeScore),exp_zero]

theorem exp_inf_model (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 inf32)=value32 zero32 := by
  change (if inf32=afterScore then value32 afterExp else if inf32=beforeScore then value32 beforeExp else
    value32 (FP.ExponentialExact.tlExp (expResidual rest) inf32))=_
  rw [if_neg (by decide +kernel : inf32≠afterScore),if_neg (by decide +kernel : inf32≠beforeScore),exp_inf]

theorem dot_qk (n : Nat) (candidate firstCol : Bool) :
    wordDot (n+1) (fun i=>inputQ candidate i.val) (fun i=>if i.val=0 ∧ firstCol then k16 else zero16)=
      (if firstCol then dotFirst candidate else zero32) := by
  unfold wordDot
  rw [List.finRange_succ,List.foldl_cons]
  simp only [Fin.val_zero,true_and,inputQ,if_true]
  change ((List.finRange n).map Fin.succ).foldl (fun acc i => FP.add .ieeeValue acc
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (inputQ candidate i.val))
      (FP.cast .fp32 .ieeeValue (if i.val=0 ∧ firstCol then k16 else zero16))))
    (FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (rawQ candidate))
      (FP.cast .fp32 .ieeeValue (if firstCol then k16 else zero16))))=_
  have seed : FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (rawQ candidate))
      (FP.cast .fp32 .ieeeValue (if firstCol then k16 else zero16))) =
      (if firstCol then dotFirst candidate else zero32) := by cases candidate <;> cases firstCol <;> decide +kernel
  rw [seed]
  apply fold_fixed
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  have h : i.succ.val≠0 := by simp
  simp only [inputQ,h,false_and,if_false,widen_zero,product_zero]
  cases candidate <;> cases firstCol <;> decide +kernel

theorem output_sum (n : Nat) (candidate : Bool) :
    wordDot (n+2) (fun j=>pWord candidate j.val) (fun j=>sparseV j.val)=result32 candidate := by
  unfold wordDot
  rw [List.finRange_succ (n:=n+1),List.foldl_cons]
  change ((List.finRange (n+1)).map Fin.succ).foldl (fun acc j => FP.add .ieeeValue acc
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
    simp only [pWord,expWord,firstSecond,if_neg h,second,if_true,if_false] <;> decide +kernel

theorem result_narrow (candidate : Bool) :
    FP.cast .bf16 .ieeeValue (result32 candidate)=result16 candidate := by cases candidate <;> decide +kernel

#axiomsClean row_max
#axiomsClean row_sum
#axiomsClean dot_qk
#axiomsClean output_sum
end
end VeriTile.Triton.FP.ScaleInGemm

import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
namespace VeriTile.Triton.FP.TEMlaPair
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

abbrev positive32 := FP.Value.infinity .fp32 Bool.false
def score32 : FP.Value .fp32 := FP.mul .ieeeValue largeSum coefficient32

def queryWord (lane : Nat) : FP.Value .bf16 :=
  if lane=0 then largeBF else if lane=1 then residualBF else zero16

def queryInput (offset : Nat) : FP.Value .bf16 := queryWord (offset % 192)

/-- Arithmetic for the repeated Q and K rows used by the counterexample. -/
theorem query_dot_words :
    wordDot 192 (fun i=>queryWord i.val) (fun _=>oneBF)=largeSum := by
  unfold wordDot
  rw [show (192 : Nat)=191+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  simp only [List.map_map]
  rw [show (191 : Nat)=190+1 from rfl,List.finRange_succ_eq_map,List.map_cons,List.foldl_cons]
  change ((List.finRange 190).map (fun j=>j.succ.succ)).foldl
      (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue
        (FP.cast .fp32 .ieeeValue (queryWord k.val)) (FP.cast .fp32 .ieeeValue oneBF)))
      (FP.add .ieeeValue
        (FP.add .ieeeValue zero32
          (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue largeBF) (FP.cast .fp32 .ieeeValue oneBF)))
        (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue residualBF) (FP.cast .fp32 .ieeeValue oneBF))) =largeSum
  rw [exact_score_before_storage]
  apply fold_fixed
  intro j seen
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp seen
  have nz : k.succ.succ.val≠0 := by simp
  have no : k.succ.succ.val≠1 := by simp
  simp only [queryWord,nz,no,if_false,widen_zero,zero_tail.1,zero_tail.2]

theorem old_score_word :
    FP.cast .bf16 .ieeeValue largeSum = (FP.Value.infinity .bf16 Bool.false) ∧
    FP.cast .fp32 .ieeeValue (FP.Value.infinity .bf16 Bool.false)=positive32 ∧
    FP.mul .ieeeValue (FP.Value.infinity .bf16 Bool.false) (FP.cast .bf16 .ieeeValue coefficient32) =
      FP.Value.infinity .bf16 Bool.false ∧
    FP.add .ieeeValue (FP.Value.infinity .bf16 Bool.false) finiteMask16=FP.Value.infinity .bf16 Bool.false ∧
    FP.add .ieeeValue (FP.Value.infinity .bf16 Bool.false) zero16=FP.Value.infinity .bf16 Bool.false := by
  decide +kernel

theorem old_softmax_words :
    FP.MaximumExact.maximumValue inf32 positive32 = positive32 ∧
    FP.MaximumExact.maximumValue positive32 positive32 = positive32 ∧
    FP.sub .ieeeValue positive32 positive32=nan32 ∧
    FP.mul .ieeeValue nan32 one32=nan32 := by
  decide +kernel

theorem new_softmax_words :
    FP.MaximumExact.maximumValue inf32 score32 = score32 ∧
    FP.MaximumExact.maximumValue score32 inf32 = score32 ∧
    FP.sub .ieeeValue score32 score32=zero32 ∧
    FP.sub .ieeeValue inf32 score32=inf32 := by
  decide +kernel

def maskedWord (i : Nat) : FP.Value .fp32 := if i=0 then score32 else inf32
def indicator (i : Nat) : FP.Value .fp32 := if i=0 then one32 else zero32

private theorem maximum_positive (n : Nat) :
    ((List.finRange (n+1)).foldl (fun x _=>FP.MaximumExact.maximumValue x positive32) inf32)=positive32 := by
  rw [List.finRange_succ_eq_map,List.foldl_cons,old_softmax_words.1]
  apply fold_fixed
  simp [old_softmax_words.2.1]

theorem old_row_maximum :
    ((List.finRange 128).foldl (fun x _=>FP.MaximumExact.maximumValue x positive32) inf32)=positive32 :=
  maximum_positive 127

theorem new_row_maximum :
    ((List.finRange 128).foldl (fun x (j : Fin 128)=>FP.MaximumExact.maximumValue x (maskedWord j.val)) inf32)=score32 := by
  rw [show (128 : Nat)=127+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  change ((List.finRange 127).map Fin.succ).foldl
    (fun x (j : Fin 128)=>FP.MaximumExact.maximumValue x (maskedWord j.val))
    (FP.MaximumExact.maximumValue inf32 score32)=score32
  rw [new_softmax_words.1]
  apply fold_fixed
  intro j seen
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp seen
  have h : k.succ.val≠0 := by simp
  simp only [maskedWord,h,if_false,new_softmax_words.2.1]

theorem old_row_total :
    ((List.finRange 128).foldl (fun acc _=>FP.add .ieeeValue acc nan32) zero32)=nan32 := by
  rw [List.finRange_succ_eq_map,List.foldl_cons,nan_add]
  apply fold_fixed
  simp [add_nan]

theorem new_row_total :
    ((List.finRange 128).foldl (fun acc (j : Fin 128)=>FP.add .ieeeValue acc (indicator j.val)) zero32)=one32 := by
  rw [show (128 : Nat)=127+1 from rfl,List.finRange_succ_eq_map,List.foldl_cons]
  change ((List.finRange 127).map Fin.succ).foldl
    (fun acc (j : Fin 128)=>FP.add .ieeeValue acc (indicator j.val))
    (FP.add .ieeeValue zero32 one32)=one32
  rw [zero_add_one]
  apply fold_fixed
  intro j seen
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp seen
  have h : k.succ.val≠0 := by simp
  simp only [indicator,h,if_false,one_add_zero]

theorem shifted_exponential (rest : Algebra Carrier) (i : Nat) :
    (selected rest).unary (some .fp32) .exp (value32 (FP.sub .ieeeValue (maskedWord i) score32)) =
      value32 (indicator i) := by
  by_cases h : i=0
  · simp only [maskedWord,indicator,h,if_true,new_softmax_words.2.2.1,exp_zero_selected]
  · simp only [maskedWord,indicator,h,if_false,new_softmax_words.2.2.2,exp_inf_selected]

theorem old_output_dot :
    wordDot 128 (fun _=>nan16) (fun _=>one16)=nan32 := by
  simp only [wordDot,widen_nan,widen_one,old_softmax_words.2.2.2]
  exact old_row_total

#axiomsClean query_dot_words
#axiomsClean old_score_word
#axiomsClean old_softmax_words
#axiomsClean new_softmax_words
#axiomsClean old_row_maximum
#axiomsClean new_row_maximum
#axiomsClean old_row_total
#axiomsClean new_row_total
#axiomsClean shifted_exponential
#axiomsClean old_output_dot
end
end VeriTile.Triton.FP.TEMlaPair

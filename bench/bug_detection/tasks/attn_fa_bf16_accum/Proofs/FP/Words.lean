import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Source

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (sample16 sample32 three third third16)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def scoreWord (key : Nat) : FP.Value .fp32 := if key<3 then zero32 else inf32

def expWord (key : Nat) : FP.Value .fp32 := if key<3 then one32 else zero32

def probabilityWord (key : Nat) : FP.Value .fp32 := if key<3 then third else zero32

def dataWord (key : Nat) : FP.Value .bf16 := if key=0 then sample16 else zero16

private theorem holdFold {α β : Type} (f : β → α → β) (value : β) (items : List α)
    (unchanged : ∀ x∈items, f value x=value) :
    items.foldl f value=value := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      rw [List.foldl_cons, unchanged item (List.mem_cons_self)]
      exact ih (fun x hx=>unchanged x (List.mem_cons_of_mem _ hx))

/-- A fixed prefix and a suffix whose steps preserve the value. The order is
the same order used by the IEEE sums, maxima, and dot products. -/
theorem fold_three {β : Type} (n : Nat) (f : β → Fin (n+3) → β) (seed : β)
    (last : β) (firstThree : f (f (f seed ⟨0,by omega⟩) ⟨1,by omega⟩) ⟨2,by omega⟩=last)
    (unchanged : ∀ j : Fin n, f last j.succ.succ.succ=last) :
    (List.finRange (n+3)).foldl f seed=last := by
  rw [List.finRange_succ (n:=n+2), List.foldl_cons,List.foldl_map,
      List.finRange_succ (n:=n+1), List.foldl_cons,List.foldl_map,
      List.finRange_succ (n:=n), List.foldl_cons,List.foldl_map]
  change (List.finRange n).foldl (fun a j=>f a j.succ.succ.succ)
    (f (f (f seed ⟨0,by omega⟩) ⟨1,by omega⟩) ⟨2,by omega⟩)=last
  rw [firstThree]
  exact holdFold _ _ _ (fun x _=>unchanged x)

theorem max_words (n : Nat) :
    (List.finRange (n+3)).foldl (fun a j=>FP.MaximumExact.maximumValue a (scoreWord j.val)) inf32=zero32 := by
  refine fold_three n _ _ _ ?_ ?_
  · simp only [scoreWord,show 0<3 by decide,show 1<3 by decide,show 2<3 by decide,if_true]
    decide +kernel
  · intro j
    have high : ¬j.succ.succ.succ.val<3 := by simp only [Fin.val_succ]; omega
    rw [scoreWord,if_neg high]
    exact max_zero_inf

theorem sum_words (n : Nat) :
    (List.finRange (n+3)).foldl (fun a j=>FP.add .ieeeValue a (expWord j.val)) zero32=three := by
  refine fold_three n _ _ _ ?_ ?_
  · simp only [expWord,show 0<3 by decide,show 1<3 by decide,show 2<3 by decide,if_true]
    decide +kernel
  · intro j
    have high : ¬j.succ.succ.succ.val<3 := by simp only [Fin.val_succ]; omega
    rw [expWord,if_neg high]
    decide +kernel

theorem dot_words (n : Nat) :
    FP.cast .bf16 .ieeeValue ((List.finRange (n+3)).foldl (fun a j=>FP.add .ieeeValue a
      (FP.mul .ieeeValue (probabilityWord j.val) (FP.cast .fp32 .ieeeValue (dataWord j.val)))) zero32)
      =FP.Value.ofBits .bf16 0x3e2d := by
  have exactDot : (List.finRange (n+3)).foldl (fun a j=>FP.add .ieeeValue a
      (FP.mul .ieeeValue (probabilityWord j.val) (FP.cast .fp32 .ieeeValue (dataWord j.val)))) zero32
      =FP.mul .ieeeValue third sample32 := by
    refine fold_three n _ _ _ ?_ ?_
    · simp only [probabilityWord,dataWord,show 0<3 by decide,show 1<3 by decide,show 2<3 by decide,
        show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,if_true,if_false]
      decide +kernel
    · intro j
      have high : ¬j.succ.succ.succ.val<3 := by simp only [Fin.val_succ]; omega
      have nonzero : j.succ.succ.succ.val≠0 := by simp only [Fin.val_succ]; omega
      rw [probabilityWord,if_neg high,dataWord,if_neg nonzero]
      decide +kernel
  rw [exactDot]
  exact VeriTile.Triton.FP.OnlineSoftmax.fp32_dot_write

#axiomsClean fold_three
#axiomsClean max_words
#axiomsClean sum_words
#axiomsClean dot_words
end
end VeriTile.Triton.FP.AttentionBF16Accum

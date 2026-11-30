import bench.bug_detection.tasks.attention__sq16.Proofs.FP.SelectedModel

namespace VeriTile.Triton.FP.FiniteMaskAttention
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

inductive KnownSize : Nat → Prop where
  | seq16 : KnownSize 14
  | seq64 : KnownSize 62
  | seq256 : KnownSize 254

def scoreWord (candidate : Bool) (col : Nat) :=
  if col=0 then score32 else fillValue candidate

def expWord (candidate : Bool) (col : Nat) :=
  if (decide (col=0) != candidate) then one32 else zero32

def totalWord (n : Nat) (candidate : Bool) :=
  if candidate then FP.round .fp32 .ieeeValue ((n+1 : Nat) : Rat) else one32

def probabilityWord (n : Nat) (candidate : Bool) (col : Nat) :=
  FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (expWord candidate col) (totalWord n candidate))

def outWord32 (candidate : Bool) := if candidate then zero32 else one32
def outWord16 (candidate : Bool) := if candidate then zero16 else one16

def valueWord (col : Nat) := if col=0 then one16 else zero16

theorem finRange_two (n : Nat) :
    List.finRange (n+2) = 0 :: (Fin.succ (0 : Fin (n+1))) ::
      (List.finRange n).map (fun i => i.succ.succ) := by
  rw [List.finRange_succ (n:=n+1),List.finRange_succ (n:=n)]
  simp only [List.map_cons,List.map_map,Function.comp_def]

theorem seed_max : FP.MaximumExact.maximumValue inf32 score32=score32 := by decide +kernel
theorem first_mask_max (candidate : Bool) : FP.MaximumExact.maximumValue score32 (fillValue candidate)=maxValue candidate := by
  cases candidate <;> decide +kernel
theorem next_mask_max (candidate : Bool) : FP.MaximumExact.maximumValue (maxValue candidate) (fillValue candidate)=maxValue candidate := by
  cases candidate <;> decide +kernel

theorem row_max (n : Nat) (candidate : Bool) :
    (List.finRange (n+2)).foldl
      (fun carry j => FP.MaximumExact.maximumValue carry (scoreWord candidate j.val)) inf32 =
      maxValue candidate := by
  rw [finRange_two,List.foldl_cons,List.foldl_cons]
  change ((List.finRange n).map (fun (i : Fin n) => i.succ.succ)).foldl
    (fun carry j => FP.MaximumExact.maximumValue carry (scoreWord candidate j.val))
    (FP.MaximumExact.maximumValue (FP.MaximumExact.maximumValue inf32 score32) (fillValue candidate)) = _
  rw [seed_max,first_mask_max]
  apply fold_fixed
  intro j inRange
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp inRange
  have nonzero : k.succ.succ.val≠0 := by simp
  simp only [scoreWord,if_neg nonzero,next_mask_max]

theorem row_exp_sum (n : Nat) (size : KnownSize n) (candidate : Bool) :
    (List.finRange (n+2)).foldl
      (fun acc j => FP.add .ieeeValue acc (expWord candidate j.val)) zero32 = totalWord n candidate := by
  cases size <;> cases candidate <;> decide +kernel

theorem centered_original_first : FP.sub .ieeeValue score32 score32=zero32 := by decide +kernel
theorem centered_original_mask : FP.sub .ieeeValue originalMask score32=originalMask := by decide +kernel
theorem centered_candidate_first : FP.sub .ieeeValue score32 candidateMask=candidateShifted := by decide +kernel
theorem centered_candidate_mask : FP.sub .ieeeValue candidateMask candidateMask=zero32 := by decide +kernel

theorem row_first_exp (rest : Algebra Carrier) (candidate : Bool) (col : Nat) :
    (model rest).unary (some .fp32) .exp
      ((model rest).binary (some .fp32) .real .sub (value32 (scoreWord candidate col))
        (value32 (maxValue candidate))) =
      value32 (expWord candidate col) := by
  cases candidate <;> by_cases h : col=0
  · simpa [scoreWord,expWord,maxValue,h,sub_word,centered_original_first] using exp_zero_word rest
  · simpa [scoreWord,expWord,maxValue,fillValue,h,sub_word,centered_original_mask] using
      exp_underflow rest originalMask (Or.inl rfl)
  · simpa [scoreWord,expWord,maxValue,h,sub_word,centered_candidate_first] using
      exp_underflow rest candidateShifted (Or.inr rfl)
  · simpa [scoreWord,expWord,maxValue,fillValue,h,sub_word,centered_candidate_mask] using exp_zero_word rest

theorem first_product (n : Nat) (size : KnownSize n) (candidate : Bool) :
    FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (probabilityWord n candidate 0))
        (FP.cast .fp32 .ieeeValue one16))=outWord32 candidate := by
  cases size <;> cases candidate <;> decide +kernel

theorem other_product (n : Nat) (size : KnownSize n) (candidate : Bool) (col : Nat) (h : col≠0) :
    FP.add .ieeeValue (outWord32 candidate)
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (probabilityWord n candidate col))
        (FP.cast .fp32 .ieeeValue zero16))=outWord32 candidate := by
  unfold probabilityWord expWord
  simp only [h,decide_false]
  cases size <;> cases candidate <;> decide +kernel

theorem row_dot (n : Nat) (size : KnownSize n) (candidate : Bool) :
    wordDot (n+2) (fun j=>probabilityWord n candidate j.val) (fun j=>valueWord j.val) =
      outWord32 candidate := by
  unfold wordDot
  rw [List.finRange_succ (n:=n+1),List.foldl_cons]
  change ((List.finRange (n+1)).map Fin.succ).foldl (fun acc j => FP.add .ieeeValue acc
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (probabilityWord n candidate j.val))
      (FP.cast .fp32 .ieeeValue (valueWord j.val))))
    (FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (probabilityWord n candidate 0))
        (FP.cast .fp32 .ieeeValue one16)))=_
  rw [first_product n size candidate]
  apply fold_fixed
  intro j inRange
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp inRange
  have h : k.succ.val≠0 := by simp
  simpa only [valueWord,if_neg h] using other_product n size candidate k.succ.val h

theorem narrow_output (candidate : Bool) :
    FP.cast .bf16 .ieeeValue (outWord32 candidate)=outWord16 candidate := by cases candidate <;> decide +kernel

#axiomsClean row_max
#axiomsClean row_exp_sum
#axiomsClean row_first_exp
#axiomsClean row_dot
#axiomsClean narrow_output
end
end VeriTile.Triton.FP.FiniteMaskAttention

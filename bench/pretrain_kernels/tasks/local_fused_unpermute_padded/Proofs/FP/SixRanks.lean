import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.UnpermuteInput
namespace VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PaddedRoutes
open VeriTile.Triton.FP.PermutePair (Word store32)
noncomputable section
set_option maxHeartbeats 2000000

def fav (row e : Nat) : Bool := decide (row < 214 ∨ e < 5 ∨ e = extra 5 214 row)
def encoded (f : Bool) : FP.Value .fp32 := if f then FP.Value.zero .fp32 else minusOne
def word (row e : Nat) : Word := store32 (encoded (fav row e))
theorem equalEncoded (a b : Bool) : FP.eq .ieeeValue (encoded a) (encoded b) = decide (a=b) := by
  cases a <;> cases b <;> decide +kernel
theorem lessEncoded (a b : Bool) : FP.lt .ieeeValue (encoded a) (encoded b) = (!a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem readWord (row e : Nat) (he : e < 128) :
    parameterWord 5 214 (row * 128 + e) = word row e := by
  have hdiv : (row*128+e)/128=row := by omega
  have hmod : (row*128+e)%128=e := by omega
  by_cases early : row < 214 <;> simp [parameterWord,score,word,encoded,fav,active,hdiv,hmod,early]

def zerosBefore (row c : Nat) : Int :=
  if row < 214 then (c : Int)
  else (min 5 c : Nat) + (if extra 5 214 row < c then 1 else 0 : Int)

theorem extraBounds (row : Nat) (bounded : row < 256) : 5 ≤ extra 5 214 row ∧ extra 5 214 row < 48 := by
  unfold extra
  split <;> omega

theorem zerosStep (row c : Nat) :
    zerosBefore row (c+1) = zerosBefore row c + (if fav row c then 1 else 0) := by
  have larger : 5 ≤ extra 5 214 row := by unfold extra; split <;> omega
  simp only [zerosBefore,fav,decide_eq_true_eq]
  by_cases early : row < 214
  · simp [early]
  · simp only [early, if_false, false_or]
    split_ifs <;> omega

def ranking (row c j : Nat) : Int :=
  if fav row j then zerosBefore row (min c j)
  else zerosBefore row c + (min c j : Nat) - zerosBefore row (min c j)

theorem rankZero (row j : Nat) : ranking row 0 j = 0 := by
  simp [ranking,zerosBefore]

theorem rankStep (row c j : Nat) :
    ranking row (c+1) j = ranking row c j +
      (if (fav row c = Bool.true ∧ fav row j = Bool.false) ∨ (fav row c = fav row j ∧ c < j) then 1 else 0) := by
  by_cases earlier : c < j
  · have hc : c+1 ≤ j := by omega
    cases h1 : fav row c <;> cases h2 : fav row j <;>
      simp [ranking,earlier,Nat.min_eq_left hc,Nat.min_eq_left earlier.le,zerosStep,h1,h2] <;> omega
  · have hc : j ≤ c := by omega
    cases h1 : fav row c <;> cases h2 : fav row j <;>
      simp [ranking,earlier,Nat.min_eq_right hc,Nat.min_eq_right (Nat.le.step hc),zerosStep,h1,h2] <;> omega

def wanted (row lane : Nat) : Nat :=
  if row < 214 ∨ lane < 5 then lane else extra 5 214 row

theorem rankSelect (row lane j : Nat) (hr : row < 256) (hl : lane < 6) (hj : j < 128) :
    (ranking row 128 j = (lane : Int)) ↔ j = wanted row lane := by
  have ⟨lo,hi⟩ := extraBounds row hr
  by_cases early : row < 214
  · simp [ranking,zerosBefore,wanted,fav,early,Nat.min_eq_right hj.le]
  · simp only [ranking,zerosBefore,wanted,fav,decide_eq_true_eq,early,if_false,false_or,Nat.min_eq_right hj.le,
      show min 5 128 = 5 by decide,show extra 5 214 row < 128 by omega,if_true]
    split_ifs <;> omega

theorem wantedBound (row lane : Nat) (hr : row < 256) (hl : lane < 6) : wanted row lane < 128 := by
  have := extraBounds row hr
  unfold wanted
  split <;> omega

theorem wantedZero (row lane : Nat) (hr : row < 256) (hl : lane < 6) :
    word row (wanted row lane) = store32 (FP.Value.zero .fp32) := by
  simp only [word,encoded,fav,decide_eq_true_eq,wanted]
  by_cases early : row < 214 <;> by_cases small : lane < 5 <;> simp [early,small]

#axiomsClean rankStep
#axiomsClean rankSelect
#axiomsClean readWord
end
end VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.SixRanks

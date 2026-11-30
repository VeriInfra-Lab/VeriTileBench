import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words
import Mathlib.Data.List.Sort

namespace VeriTile.Triton.FP.PaddedRoutes

open VeriTile Triton
open VeriTile.Triton.FP.PermutePair (Word store32)
open scoped BigOperators

/-- The first rows route the last top-k slot to the first available expert.
The remaining rows each route it to a different expert. -/
def extra (fixedExperts initial row : Nat) : Nat :=
  if row < initial then fixedExperts else fixedExperts + 1 + (row - initial)

def active (fixedExperts chosen expert : Nat) : Bool :=
  decide (expert < fixedExperts ∨ expert = chosen)

def minusOne : FP.Value .fp32 := FP.Value.ofBits .fp32 0xbf800000

def score (fixedExperts initial address : Nat) : Word :=
  store32 (if active fixedExperts (extra fixedExperts initial (address / 128)) (address % 128)
           then FP.Value.zero .fp32 else minusOne)

noncomputable def decode (w : Word) : ℝ := (w.f32.toRat?.getD 0 : ℝ)

theorem decode_score (p n i : Nat) :
    decode (score p n i) = if active p (extra p n (i / 128)) (i % 128) then 0 else -1 := by
  have z : ((FP.Value.zero .fp32).toRat?.getD 0 : ℚ) = 0 := by decide +kernel
  have m : (minusOne.toRat?.getD 0 : ℚ) = -1 := by decide +kernel
  unfold score
  split <;> simp_all [decode, store32]

def precedes (fixedExperts chosen : Nat) (a b : Fin 128) : Bool :=
  if active fixedExperts chosen a.val = active fixedExperts chosen b.val then decide (a.val ≤ b.val)
  else active fixedExperts chosen a.val

theorem real_order (p w : Nat) (a b : Fin 128) :
    decide (((if active p w a.val then 0 else -1 : ℝ) > (if active p w b.val then 0 else -1 : ℝ)) ∨
      ((if active p w a.val then 0 else -1 : ℝ) = (if active p w b.val then 0 else -1 : ℝ) ∧ a.val ≤ b.val)) =
      precedes p w a b := by
  classical
  cases ha : active p w a.val <;> cases hb : active p w b.val <;>
    simp [ha,hb,precedes]

def rankAt (fixedExperts chosen lane : Nat) : Nat :=
  (((List.finRange 128).mergeSort (precedes fixedExperts chosen)).getD lane 0).val

private theorem stable_partition (p w : Nat) :
    (List.finRange 128).mergeSort (precedes p w) =
      (List.finRange 128).filter (fun e => active p w e.val) ++
      (List.finRange 128).filter (fun e => !active p w e.val) := by
  let chosen := fun e : Fin 128 => active p w e.val
  let xs := List.finRange 128
  have trans (i j k : Fin 128) : precedes p w i j → precedes p w j k → precedes p w i k := by
    cases hi : active p w i.val <;> cases hj : active p w j.val <;> cases hk : active p w k.val <;>
      simp [precedes,hi,hj,hk] <;> omega
  have total (i j : Fin 128) : precedes p w i j || precedes p w j i := by
    cases hi : active p w i.val <;> cases hj : active p w j.val <;>
      simp [precedes,hi,hj] <;> omega
  have anti (i j : Fin 128) : precedes p w i j → precedes p w j i → i = j := by
    cases hi : active p w i.val <;> cases hj : active p w j.val <;>
      simp [precedes,hi,hj] <;> omega
  have ascending : xs.Pairwise (fun (a b : Fin 128) => a.val ≤ b.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj order
    simp [xs,List.getElem_finRange]
    omega
  have mono (flag : Bool) :
      (xs.filter fun e => decide (chosen e = flag)).Pairwise (fun a b => precedes p w a b = Bool.true) := by
    rw [List.pairwise_filter]
    apply ascending.imp
    intro a b h ha hb
    simp only [decide_eq_true_eq] at ha hb
    change active p w a.val = flag at ha
    change active p w b.val = flag at hb
    simp [precedes,ha,hb,h]
  apply ((List.mergeSort_perm xs (precedes p w)).trans (List.filter_append_perm chosen xs).symm).eq_of_pairwise
    (le := fun a b => precedes p w a b = Bool.true) (fun _ _ _ _ => anti _ _)
    (List.pairwise_mergeSort trans total xs)
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · simpa [chosen] using mono Bool.true
  · simpa [chosen] using mono Bool.false
  · intro i hi j hj
    simp only [List.mem_filter] at hi hj
    have notChosen : chosen j = Bool.false := by simpa using hj.2
    simpa [precedes,show active p w i.val = Bool.true from hi.2,show active p w j.val = Bool.false from notChosen]

def filteredRank (p w lane : Nat) : Nat :=
  ((((List.finRange 128).filter fun e => active p w e.val) ++
    (List.finRange 128).filter (fun e => !active p w e.val)).getD lane 0).val

theorem rank_eq_filter (p w i : Nat) : rankAt p w i = filteredRank p w i := by
  unfold rankAt filteredRank
  rw [stable_partition]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem first_route (w : Fin 107) : rankAt 0 w.val 0 = w.val := by
  rw [rank_eq_filter]
  revert w
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem sixth_route (w : Fin 43) (lane : Fin 6) :
    rankAt 5 (5 + w.val) lane.val = if lane.val < 5 then lane.val else 5 + w.val := by
  rw [rank_eq_filter]
  revert w lane
  decide +kernel

/-- FP32 metadata scores use positive zero for every expert in the initial
rows. In the remaining rows, exactly the nominated experts have score zero
and every other expert has score minus one. -/
def parameterWord (p n address : Nat) : Word :=
  if address / 128 < n then store32 (FP.Value.zero .fp32) else score p n address

def rowScore (p n row expert : Nat) : ℝ :=
  if row < n ∨ active p (extra p n row) expert then 0 else -1

theorem read_parameter (p n row : Nat) (expert : Fin 128) :
    decode (parameterWord p n (row * 128 + expert.val)) = rowScore p n row expert.val := by
  have div : (row * 128 + expert.val) / 128 = row := by omega
  have rem : (row * 128 + expert.val) % 128 = expert.val := by omega
  have z : ((FP.Value.zero .fp32).toRat?.getD 0 : ℚ) = 0 := by decide +kernel
  by_cases initialRow : row < n
  · simp [parameterWord, div, initialRow, rowScore, decode, store32, z]
  · simp [parameterWord, div, rem, initialRow, decode_score, rowScore]

theorem ordered_initial (p : Nat) (a b : Fin 128) :
    precedes p p a b = decide (a.val ≤ b.val) := by
  unfold precedes active
  by_cases ha : a.val ≤ p <;> by_cases hb : b.val ≤ p <;>
    simp [show (a.val < p ∨ a.val = p) ↔ a.val ≤ p by omega,
      show (b.val < p ∨ b.val = p) ↔ b.val ≤ p by omega, ha, hb] <;> omega

theorem ordered_scores (p n row : Nat) (a b : Fin 128) :
    decide (rowScore p n row a.val > rowScore p n row b.val ∨
      rowScore p n row a.val = rowScore p n row b.val ∧ a.val ≤ b.val) =
    precedes p (extra p n row) a b := by
  classical
  by_cases initialRow : row < n
  · simp [rowScore,extra,initialRow,ordered_initial]
  · simpa only [rowScore,initialRow,false_or] using real_order p (extra p n row) a b

def picked (p n row expert : Nat) : Prop := expert < p ∨ expert = extra p n row

instance (p n row expert : Nat) : Decidable (picked p n row expert) :=
  inferInstanceAs (Decidable (_ ∨ _))

def count (p n : Nat) (expert : Fin 128) : Int :=
  ∑ row : Fin 256, if picked p n row.val expert.val then (1 : Int) else 0

def paddedCount (p n : Nat) : Int :=
  ∑ expert : Fin 128, ((count p n expert + 15) / 16) * 16

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem capacity_one : paddedCount 0 150 = 1856 := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem capacity_six : paddedCount 5 214 = 2176 := by decide +kernel

#axiomsClean read_parameter
#axiomsClean ordered_scores
#axiomsClean capacity_one
#axiomsClean capacity_six

#axiomsClean decode_score
#axiomsClean real_order
#axiomsClean first_route
#axiomsClean sixth_route

end VeriTile.Triton.FP.PaddedRoutes

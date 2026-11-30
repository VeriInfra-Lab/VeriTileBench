import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles
import Mathlib.Data.List.FinRange

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

def plus24 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4b80
def minus24 : FP.Value .bf16 := FP.Value.ofBits .bf16 0xcb80
def unit16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3f80
def upstream16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4480
def high32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x4b800000
def low32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0xcb800000
def close32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0xcb7fffff

def rowInput (i : Nat) : FP.Value .bf16 :=
  if i=0 then plus24 else if i=96 then unit16 else if i=97 then minus24 else plus16

def contribution (i : Nat) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue unit16) (FP.cast .fp32 .ieeeValue (rowInput i))

theorem contributions :
    contribution 0=high32 ∧ contribution 96=one32 ∧ contribution 97=low32 := by decide +kernel

theorem zero_contribution (i : Nat) (a : i≠0) (b : i≠96) (c : i≠97) :
    contribution i=zero32 := by
  simp only [contribution,rowInput,if_neg a,if_neg b,if_neg c]
  decide +kernel

theorem nonlabel_gradient :
    FP.cast .fp32 .ieeeValue upstream16=vocabSize ∧
    FP.div .ieeeValue vocabSize vocabSize=one32 ∧
    FP.mul .ieeeValue one32 one32=one32 ∧
    one32.neg.neg=one32 ∧ FP.add .ieeeValue one32 zero32=one32 ∧
    FP.cast .bf16 .ieeeValue one32=unit16 ∧ FP.cast .bf16 .ieeeValue zero32=plus16 := by
  decide +kernel

theorem addition_schedule :
    FP.add .ieeeValue zero32 high32=high32 ∧
    FP.add .ieeeValue high32 one32=high32 ∧
    FP.add .ieeeValue high32 low32=zero32 ∧
    FP.add .ieeeValue zero32 one32=one32 ∧
    FP.add .ieeeValue one32 low32=close32 ∧
    FP.add .ieeeValue high32 close32=one32 := by
  decide +kernel

def dotRange (first width : Nat) (seed : FP.Value .fp32) : FP.Value .fp32 :=
  (List.range' first width).foldl (fun a i=>FP.add .ieeeValue a (contribution i)) seed

theorem dotRange_finRange (first width : Nat) (seed : FP.Value .fp32) :
    (List.finRange width).foldl
      (fun a (j : Fin width) => FP.add .ieeeValue a (contribution (first + j.val))) seed =
      dotRange first width seed := by
  have ranged : List.range' first width = (List.range width).map (first + ·) := by
    rw [List.range_eq_range', List.map_add_range', Nat.add_zero]
  rw [dotRange, ranged, ← List.map_coe_finRange_eq_range, List.foldl_map, List.foldl_map]

theorem zero_weight_product (row : Nat) :
    FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (rowInput row)) zero32) = zero32 := by
  unfold rowInput
  split <;> try decide +kernel
  split <;> try decide +kernel
  split <;> decide +kernel

theorem append_dot_range (first m n : Nat) (seed : FP.Value .fp32) :
    dotRange first (m+n) seed=dotRange (first+m) n (dotRange first m seed) := by
  unfold dotRange
  rw [←List.range'_append_1,List.foldl_append]

theorem empty_dot (first width : Nat) (seed : FP.Value .fp32)
    (positions : ∀ i ∈ List.range' first width, i≠0 ∧ i≠96 ∧ i≠97)
    (zero : FP.add .ieeeValue seed zero32=seed) :
    dotRange first width seed=seed := by
  unfold dotRange
  apply foldl_fixed
  intro i inside
  obtain ⟨a,b,c⟩ := positions i inside
  rw [zero_contribution i a b c,zero]

theorem dot_first_chunk : dotRange 0 96 zero32=high32 := by
  unfold dotRange
  rw [show List.range' 0 96 = 0 :: List.range' 1 95 by rfl,List.foldl_cons,contributions.1,addition_schedule.1]
  change dotRange 1 95 high32=_
  apply empty_dot
  · intro i inRange
    have span := List.mem_range'_1.mp inRange
    omega
  · decide +kernel

theorem dot_second_chunk (seed middle final : FP.Value .fp32)
    (first : FP.add .ieeeValue seed one32=middle) (second : FP.add .ieeeValue middle low32=final)
    (rest : FP.add .ieeeValue final zero32=final) :
    dotRange 96 96 seed=final := by
  unfold dotRange
  rw [show List.range' 96 96 = 96 :: 97 :: List.range' 98 94 by rfl,
    List.foldl_cons,List.foldl_cons,contributions.2.1,contributions.2.2,first,second]
  change dotRange 98 94 final=_
  apply empty_dot _ _ _ _ rest
  intro i inRange
  have span := List.mem_range'_1.mp inRange
  omega

theorem original_dot_output : dotRange 0 320 zero32=zero32 := by
  rw [show 320=96+224 by rfl,append_dot_range,dot_first_chunk]
  change dotRange 96 224 high32=_
  rw [show 224=96+128 by rfl,append_dot_range,dot_second_chunk high32 high32 zero32
    addition_schedule.2.1 addition_schedule.2.2.1 (by decide +kernel)]
  apply empty_dot
  · intro i inRange
    have span := List.mem_range'_1.mp inRange
    omega
  · decide +kernel

theorem candidate_dot_parts :
    dotRange 0 96 zero32=high32 ∧ dotRange 96 96 zero32=close32 ∧
    dotRange 192 96 zero32=zero32 ∧ dotRange 288 32 zero32=zero32 := by
  refine ⟨dot_first_chunk, dot_second_chunk zero32 one32 close32
    addition_schedule.2.2.2.1 addition_schedule.2.2.2.2.1 (by decide +kernel),?_,?_⟩
  all_goals
    apply empty_dot
    · intro i inRange
      have span := List.mem_range'_1.mp inRange
      omega
    · decide +kernel

theorem candidate_dot_output :
    FP.add .ieeeValue (FP.add .ieeeValue (FP.add .ieeeValue (dotRange 0 96 zero32)
      (dotRange 96 96 zero32)) (dotRange 192 96 zero32)) (dotRange 288 32 zero32)
      =one32 := by
  rw [candidate_dot_parts.1,candidate_dot_parts.2.1,candidate_dot_parts.2.2.1,candidate_dot_parts.2.2.2]
  decide +kernel

#axiomsClean nonlabel_gradient
#axiomsClean original_dot_output
#axiomsClean candidate_dot_parts
#axiomsClean candidate_dot_output
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

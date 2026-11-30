import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateJoined

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseJoinedValueWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open SparseOverflowWords (candidateValue candidateTerm max16)
open SparseOverflowReduction (candidate_probability)

def byKey (k : Nat) : FP.Value .bf16 :=
  if k < 2 then positiveInf16 else if k = 2 then max16 else plus16

theorem candidate_by_key (k : Fin 128) : candidateValue k = byKey k.val := by
  unfold candidateValue candidateTerm
  rw [candidate_probability, candidate_probability]
  rw [show (1 : Fin 128).val = 1 from rfl, show (2 : Fin 128).val = 2 from rfl]
  by_cases early : k.val < 2
  · have one : k.val ≤ 1 := by omega
    have two : k.val ≤ 2 := by omega
    rw [if_pos one, if_pos two, byKey, if_pos early]
    decide +kernel
  · by_cases middle : k.val = 2
    · have one : ¬ k.val ≤ 1 := by omega
      have two : k.val ≤ 2 := by omega
      rw [if_neg one, if_pos two, byKey, if_neg early, if_pos middle]
      decide +kernel
    · have one : ¬ k.val ≤ 1 := by omega
      have two : ¬ k.val ≤ 2 := by omega
      rw [if_neg one, if_neg two, byKey, if_neg early, if_neg middle]
      decide +kernel

theorem cast_word (i : Nat) : FP.cast .bf16 .ieeeValue (SparseOverflowCandidateDot.valueWord i) =
    if i / 16384 = 0 ∧ i % 128 = 0 then byKey (i / 128 % 128) else plus16 := by
  unfold SparseOverflowCandidateDot.valueWord
  by_cases selected : i / 16384 = 0 ∧ i % 128 = 0
  · rw [if_pos selected, if_pos selected]
    exact candidate_by_key ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩
  · rw [if_neg selected, if_neg selected]
    decide +kernel

def cell (i : Nat) : FP.Value .bf16 :=
  if i = 0 ∨ i = 1024 then positiveInf16 else if i = 2048 then max16 else plus16

theorem joined_cell (i : Nat) (bound : i < 262144) : SparseCandidateJoined.valueWord i = cell i := by
  let row := i / 1024 % 256
  let src := (row - 0) % 128 * 1024 + i / 128 % 8 * 128 + i % 128
  change (if row < 128 then FP.cast .bf16 .ieeeValue (SparseOverflowCandidateDot.valueWord
    (SparseOverflowCandidateCast.address src)) else plus16) = cell i
  by_cases inside : row < 128
  · rw [if_pos inside, cast_word]
    have rowEq : row = i / 1024 := Nat.mod_eq_of_lt (by omega)
    have short : i / 1024 < 128 := rowEq ▸ inside
    have divs : i / 128 / 8 = i / 1024 := by rw [Nat.div_div_eq_div_mul]
    have srcEq : src = i := by
      dsimp only [src]
      rw [Nat.sub_zero,Nat.mod_eq_of_lt inside,rowEq]
      omega
    have decode (g k c : Nat) (hk : k < 128) (hc : c < 128) :
        (g*16384+k*128+c)/16384 = g ∧ (g*16384+k*128+c)%128 = c ∧
        (g*16384+k*128+c)/128%128 = k := by omega
    have parts := decode (i/128%8) (i/1024%128) (i%128) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have select : ((SparseOverflowCandidateCast.address i) / 16384 = 0 ∧
        (SparseOverflowCandidateCast.address i) % 128 = 0) ↔ i % 1024 = 0 := by
      dsimp only [SparseOverflowCandidateCast.address]
      rw [parts.1,parts.2.1]
      omega
    have key : (SparseOverflowCandidateCast.address i) / 128 % 128 = i / 1024 :=
      parts.2.2.trans (Nat.mod_eq_of_lt short)
    rw [srcEq,key]
    simp only [select]
    unfold byKey cell
    by_cases atColumn : i % 1024 = 0
    · rw [if_pos atColumn]
      have early : (i / 1024 < 2) ↔ i = 0 ∨ i = 1024 := by omega
      have two : (i / 1024 = 2) ↔ i = 2048 := by omega
      simp only [early, two]
    · have early : ¬ (i = 0 ∨ i = 1024) := by omega
      have two : i ≠ 2048 := by omega
      rw [if_neg atColumn, if_neg early, if_neg two]
  · have first : ¬ (i = 0 ∨ i = 1024) := by dsimp only [row] at inside; omega
    have second : i ≠ 2048 := by dsimp only [row] at inside; omega
    rw [if_neg inside, cell, if_neg first, if_neg second]

#axiomsClean candidate_by_key
#axiomsClean joined_cell
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseJoinedValueWords

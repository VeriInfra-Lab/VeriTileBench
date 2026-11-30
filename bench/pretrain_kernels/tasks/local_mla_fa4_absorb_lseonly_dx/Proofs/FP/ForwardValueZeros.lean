import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardValueWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardValueZeros

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability activeCount countWord)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open ForwardValueWords (product weight rowWord rowSum)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

private def valueTerm (denominator numerator : FP.Value .fp32) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue
    (FP.cast .bf16 .ieeeValue (FP.div .ieeeValue numerator denominator)))
    (FP.cast .fp32 .ieeeValue keyLatent)

private def grouped (active inactive : FP.Value .fp32) (row : Fin 128) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (ForwardValueWords.sum (fun lane : Fin 128 => if lane.val ≤ row.val then active else inactive))

private def fastWord (row : Fin 128) : FP.Value .bf16 :=
  let denominator := countWord (activeCount row)
  grouped (valueTerm denominator one32) (valueTerm denominator zero32) row

attribute [local irreducible] ForwardValueWords.sum List.finRange in
private theorem word_formula (row : Fin 128) : rowWord row = fastWord row := by
  unfold rowWord rowSum fastWord grouped
  congr 2
  funext lane
  by_cases active : lane.val ≤ row.val
  · simp only [product, weight, probability, local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability.weight,
      if_pos active, valueTerm]
  · simp only [product, weight, probability, local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability.weight,
      if_neg active, valueTerm]

private def good (r : Fin 128) : Bool :=
  decide (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (fastWord r)) zero32 = zero32)

private def rows (start : Nat) : List (Fin 128) :=
  ((List.finRange 128).drop start).take 16

set_option maxHeartbeats 14000000 in
private theorem rows_0 : (rows 0).all good = Bool.true := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem rows_16 : (rows 16).all good = Bool.true := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem rows_32 : (rows 32).all good = Bool.true := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem rows_48 : (rows 48).all good = Bool.true := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem rows_64 : (rows 64).all good = Bool.true := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem rows_80 : (rows 80).all good = Bool.true := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem rows_96 : (rows 96).all good = Bool.true := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem rows_112 : (rows 112).all good = Bool.true := by decide +kernel

private theorem partition :
    rows 0 ++
      rows 16 ++
      rows 32 ++
      rows 48 ++
      rows 64 ++
      rows 80 ++
      rows 96 ++
      rows 112 = List.finRange 128 := rfl

theorem times_zero (row : Fin 128) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (rowWord row)) zero32 = zero32 := by
  rw [word_formula]
  have checked : (List.finRange 128).all good = Bool.true := by
    rw [← partition]
    simp only [List.all_append, rows_0, rows_16, rows_32, rows_48, rows_64, rows_80,
    rows_96, rows_112, Bool.and_true]
  exact of_decide_eq_true (List.all_eq_true.mp checked row (List.mem_finRange row))

#axiomsClean times_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardValueZeros

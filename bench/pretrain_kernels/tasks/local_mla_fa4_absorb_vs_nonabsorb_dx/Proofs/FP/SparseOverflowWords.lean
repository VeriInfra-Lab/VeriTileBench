import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CausalProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalizeWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseValueWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowWords

open VeriTile Triton
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity positiveInf16 nan32)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (probability countWord activeCount weight)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseValueWords (reference_at_row_one)

noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def max16 := FP.Value.ofBits .bf16 0x7f7f
def max32 := FP.cast .fp32 .ieeeValue max16

/-- Rows one and two of sequence zero have the largest finite BF16 upstream word
in feature zero. Every other upstream word is positive zero. -/
def upstream (i : Nat) : FP.Value .bf16 :=
  if i = 512 ∨ i = 1024 then max16 else plus16

def projected (i : Nat) : FP.Value .bf16 :=
  if i = 1024 ∨ i = 2048 then max16 else plus16

def referenceTerm (row key : Fin 128) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (probability row key))) max32

def candidateTerm (row key : Fin 128) : FP.Value .fp32 :=
  FP.mul .ieeeValue (local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.probability
    (row.val * 128 + key.val)) max32

def referenceValue (key : Fin 128) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.add .ieeeValue (referenceTerm 1 key) (referenceTerm 2 key))

def candidateValue (key : Fin 128) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.add .ieeeValue (candidateTerm 1 key) (candidateTerm 2 key))

theorem reference_at_row_two (key : Fin 128) :
    probability 2 key =
      if key.val < 3 then FP.Value.ofBits .fp32 0x3eaaaaab else zero32 := by
  have count : countWord (activeCount (2 : Fin 128)) = FP.Value.ofBits .fp32 0x40400000 := by
    decide +kernel
  unfold probability weight
  rw [count]
  by_cases inside : key.val < 3
  · have active : key.val ≤ (2 : Fin 128).val := by
      change key.val ≤ 2
      omega
    rw [if_pos inside, if_pos active]
    decide +kernel
  · have inactive : ¬ key.val ≤ (2 : Fin 128).val := by
      change ¬ key.val ≤ 2
      omega
    rw [if_neg inside, if_neg inactive]
    decide +kernel

theorem reference_cast_is_finite (key : Fin 128) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (referenceValue key)) zero32 = zero32 := by
  unfold referenceValue referenceTerm
  rw [reference_at_row_one, reference_at_row_two]
  by_cases first : key.val < 2 <;> by_cases second : key.val < 3 <;>
    simp only [first, second, if_true, if_false] <;> decide +kernel

theorem first_reference : referenceValue 0 = FP.Value.ofBits .bf16 0x7f55 := by
  decide +kernel

theorem first_candidate : candidateValue 0 = positiveInf16 := by
  decide +kernel

theorem reference_zero_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (referenceValue 0)) zero32 = zero32 := by
  decide +kernel

theorem candidate_zero_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (candidateValue 0)) zero32 = nan32 := by
  decide +kernel

#axiomsClean first_reference
#axiomsClean reference_cast_is_finite
#axiomsClean first_candidate
#axiomsClean reference_zero_product
#axiomsClean candidate_zero_product

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowWords

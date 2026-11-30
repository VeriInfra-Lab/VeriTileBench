import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CausalProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseUpstream
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalizeWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseValueWords

open VeriTile Triton
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_bi_linear_o_wgrad
open local_mla_fa4_absorb_dx

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

abbrev half32 := FP.Value.ofBits .fp32 0x3f000000
abbrev half16 := FP.Value.ofBits .bf16 0x3f00
abbrev one16 := FP.Value.ofBits .bf16 0x3f80

/-- Row one has two causal entries. The reference normalizes by their sum. -/
theorem reference_at_row_one (key : Fin 128) :
    CausalProbability.probability 1 key = if key.val < 2 then half32 else zero32 := by
  have count : CausalProbability.countWord (CausalProbability.activeCount (1 : Fin 128)) =
      FP.Value.ofBits .fp32 0x40000000 := by decide +kernel
  unfold CausalProbability.probability CausalProbability.weight
  rw [count]
  by_cases inside : key.val < 2
  · have active : key.val ≤ (1 : Fin 128).val := by simpa using inside
    rw [if_pos inside, if_pos active]
    decide +kernel
  · have masked : ¬ key.val ≤ (1 : Fin 128).val := by simpa using inside
    rw [if_neg inside, if_neg masked]
    decide +kernel

/-- Recomputing probabilities from the rounded log normalizer yields one in both entries. -/
theorem candidate_at_row_one (key : Fin 128) :
    CandidateGradientNormalizeWords.probability (128 + key.val) =
      if key.val < 2 then one32 else zero32 := by
  have hk := key.isLt
  have row : (128 + key.val) / 128 % 128 = 1 := by omega
  have lane : (128 + key.val) % 128 = key.val := by omega
  unfold CandidateGradientNormalizeWords.probability FP.NonAbsorbWideScore.causalOff
  rw [row, lane]
  by_cases inside : key.val < 2
  · have keep : ¬ (1 : Int) < (key.val : Int) := by omega
    simp [inside, keep]
  · have mask : (1 : Int) < (key.val : Int) := by omega
    simp [inside, mask]

/-- Output projection scales the selected coefficient by one thirty-second. -/
theorem selected_output_weight :
    FP.cast .bf16 .ieeeValue
      (FP.mul .ieeeValue (SparseUpstream.outputProjection 0) (FP.Value.ofBits .fp32 0x3d000000)) =
        one16 := by decide +kernel

/-- A single nonzero upstream row contributes to two value cells. -/
theorem reference_products :
    FP.cast .bf16 .ieeeValue
      (FP.mul .ieeeValue half32 (FP.cast .fp32 .ieeeValue (SparseUpstream.upstream 512))) =
      half16 := by decide +kernel

theorem candidate_products :
    FP.cast .bf16 .ieeeValue
      (FP.mul .ieeeValue one32 (FP.cast .fp32 .ieeeValue (SparseUpstream.upstream 512))) =
      one16 := by decide +kernel

private def twoProducts (weight : FP.Value .bf16) : FP.Value .bf16 :=
  let operand := FP.cast .fp32 .ieeeValue weight
  let latent := FP.cast .fp32 .ieeeValue keyLatent
  let product := FP.mul .ieeeValue operand latent
  FP.cast .bf16 .ieeeValue (FP.add .ieeeValue product product)

theorem reference_sum : twoProducts half16 = FP.Value.ofBits .bf16 0x3f81 := by decide +kernel

theorem candidate_sum : twoProducts one16 = FP.Value.ofBits .bf16 0x4001 := by decide +kernel

theorem distinct_products : twoProducts half16 ≠ twoProducts one16 := by decide +kernel

#axiomsClean reference_at_row_one
#axiomsClean candidate_at_row_one
#axiomsClean selected_output_weight
#axiomsClean reference_products
#axiomsClean candidate_products
#axiomsClean reference_sum
#axiomsClean candidate_sum
#axiomsClean distinct_products
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseValueWords

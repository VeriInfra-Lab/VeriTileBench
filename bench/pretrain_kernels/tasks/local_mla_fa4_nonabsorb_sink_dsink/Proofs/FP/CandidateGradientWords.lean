import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateRowWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientWords

open VeriTile Triton
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability
  (activeCount active_count_pos active_count_le countWord)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateRowWords (probability weight)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 19000000

/-- The stored FP32 softmax probabilities multiply the zero upstream
gradient to positive zero on both the active and the masked lanes. -/
theorem zero_probability_product (row : Fin 128) (lane : Fin 129) :
    FP.mul .ieeeValue zero32 (probability row lane) = zero32 := by
  have checked : ∀ (n : Fin 129) (active : Bool), 0 < n.val →
      FP.mul .ieeeValue zero32
        (FP.div .ieeeValue (if active then one32 else zero32) (countWord n.val)) = zero32 := by
    decide +kernel
  simpa only [probability, weight, decide_eq_true_eq, Fin.val_mk] using
    checked ⟨activeCount row, Nat.lt_succ_of_le (active_count_le row)⟩
      (decide (lane.val ≤ row.val)) (active_count_pos row)

#axiomsClean zero_probability_product

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientWords

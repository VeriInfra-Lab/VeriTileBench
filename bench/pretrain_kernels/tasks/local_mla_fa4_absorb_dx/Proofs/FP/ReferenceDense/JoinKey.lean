import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceDense

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Stage473

private def plan : Plan :=
  ⟨"r90_z", "r90_value",
    (.map .lane (.remainder .lane 256)), 128,
    ⟨"vbmm_4"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 24576))) (.map (.sub (.map .lane (.remainder .lane 256)) 0) (.times .lane 128))) (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128))) (.quotient .lane 24576)) (.remainder .lane 16)) (.times .lane 24576)) (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 1536)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.remainder .lane 192)) (.times .lane 128))) (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128))),
    ⟨"vbmm_2"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 16384))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 256)) 128)) (.quotient .lane 16384)) (.remainder .lane 16)) (.times .lane 16384)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 16384))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 256)) 128)) (.quotient .lane 128)) (.remainder .lane 128)) (.times .lane 128))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 16384))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 256)) 128)) (.remainder .lane 128)))⟩

private theorem exact_source :
    local_mla_fa4_hd256_absorb_dx.SelectionStage.code plan "vcat_4" 524288 = (Kernels.original.surfaceBody.drop 473).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < WitnessBounds.bounds (Region.cast plan.leftSource) := by
  change (((((((((((i / 262144) % 2) * 196608) + (((i / 32768) % 8) * 24576)) + (((i % 256) - 0) * 128)) + ((i / 256) % 128)) / 24576) % 16) * 24576) + (((((((i / 262144) % 2) * 1536) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) % 192) * 128)) + ((i / 256) % 128)) < WitnessBounds.bounds "vbmm_4"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 24576) + (a2 % 192 * 128)) + a3 % 128) < 393216 := by omega
  exact (fit (((((((i / 262144) % 2) * 196608) + (((i / 32768) % 8) * 24576)) + (((i % 256) - 0) * 128)) + ((i / 256) % 128)) / 24576) (((((i / 262144) % 2) * 1536) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) (i / 256)).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < WitnessBounds.bounds (Region.cast plan.rightSource) := by
  change (((((((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 16384) % 16) * 16384) + (((((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 128) % 128) * 128)) + (((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) % 128)) < WitnessBounds.bounds "vbmm_2"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 16384) + (a2 % 128 * 128)) + a3 % 128) < 262144 := by omega
  exact (fit (((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 16384) (((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 128) ((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128))).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessBounds.bounds
      ((Kernels.original.surfaceBody.drop 473).take 5) s t := by
  obtain ⟨t, ran, _⟩ := local_mla_fa4_hd256_absorb_dx.SelectionStage.execute (arithmetic rest) WitnessBounds.bounds
    plan "vcat_4" 524288 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  exact ⟨t, pin ran exact_source⟩

#axiomsClean execute

attribute [local irreducible] Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vbmm_4" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (arithmetic rest) WitnessBounds.bounds
      ((Kernels.original.surfaceBody.drop 473).take 5) s t ∧ t.mem "vcat_4" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.SelectionStage.execute (arithmetic rest) WitnessBounds.bounds
    plan "vcat_4" 524288 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  refine ⟨t, pin ran exact_source, (readback ⟨0, by decide⟩).trans ?_⟩
  have chosen : plan.test.offset 0 < plan.threshold := by decide +kernel
  have address : plan.leftIndex.offset 0 = 0 := by decide +kernel
  simp only [Plan.words, Fin.val_mk, if_pos chosen, address]
  rw [show Region.cast plan.leftSource = "vbmm_4" from rfl, incoming, read_bf]
  rfl

#axiomsClean execute_nan
end Stage473

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceDense

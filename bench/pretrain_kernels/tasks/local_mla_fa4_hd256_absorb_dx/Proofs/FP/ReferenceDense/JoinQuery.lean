import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense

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

namespace Stage478

private def plan : Plan :=
  ⟨"r91_z", "r91_value",
    (.map .lane (.remainder .lane 256)), 192,
    ⟨"vbmm_5"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 262144)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 32768))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 256))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.quotient .lane 32768)) (.remainder .lane 16)) (.times .lane 32768)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 262144)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 32768))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 256))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 256))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 262144)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 32768))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 256))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.remainder .lane 256))),
    ⟨"vadd_12"⟩, (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 8192))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 64))) (.map (.sub (.map .lane (.remainder .lane 256)) 192) (.remainder .lane 64)))⟩

private theorem exact_source :
    SelectionStage.code plan "vcat_5" 524288 = (Kernels.original.surfaceBody.drop 478).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < WitnessInput.bounds (Region.cast plan.leftSource) := by
  change (((((((((((i / 262144) % 2) * 262144) + (((i / 32768) % 8) * 32768)) + (((i / 256) % 128) * 256)) + ((i % 256) - 0)) / 32768) % 16) * 32768) + (((((((((i / 262144) % 2) * 262144) + (((i / 32768) % 8) * 32768)) + (((i / 256) % 128) * 256)) + ((i % 256) - 0)) / 256) % 128) * 256)) + (((((((i / 262144) % 2) * 262144) + (((i / 32768) % 8) * 32768)) + (((i / 256) % 128) * 256)) + ((i % 256) - 0)) % 256)) < WitnessInput.bounds "vbmm_5"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 32768) + (a2 % 128 * 256)) + a3 % 256) < 524288 := by omega
  exact (fit (((((((i / 262144) % 2) * 262144) + (((i / 32768) % 8) * 32768)) + (((i / 256) % 128) * 256)) + ((i % 256) - 0)) / 32768) (((((((i / 262144) % 2) * 262144) + (((i / 32768) % 8) * 32768)) + (((i / 256) % 128) * 256)) + ((i % 256) - 0)) / 256) ((((((i / 262144) % 2) * 262144) + (((i / 32768) % 8) * 32768)) + (((i / 256) % 128) * 256)) + ((i % 256) - 0))).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < WitnessInput.bounds (Region.cast plan.rightSource) := by
  change ((((((i / 262144) % 2) * 65536) + (((i / 32768) % 8) * 8192)) + (((i / 256) % 128) * 64)) + (((i % 256) - 192) % 64)) < WitnessInput.bounds "vadd_12"
  have fit (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 65536) + (a2 % 8 * 8192)) + (a3 % 128 * 64)) + a4 % 64) < 131072 := by omega
  exact (fit (i / 262144) (i / 32768) (i / 256) ((i % 256) - 192)).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 478).take 5) s t := by
  obtain ⟨t, ran, _⟩ := SelectionStage.execute (arithmetic rest) WitnessInput.bounds
    plan "vcat_5" 524288 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  exact ⟨t, pin ran exact_source⟩

#axiomsClean execute
end Stage478

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense

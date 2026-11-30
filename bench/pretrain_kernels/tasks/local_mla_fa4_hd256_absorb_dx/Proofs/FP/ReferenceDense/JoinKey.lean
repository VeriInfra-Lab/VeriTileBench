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

namespace Stage473

private def plan : Plan :=
  ⟨"r90_z", "r90_value",
    (.map .lane (.remainder .lane 448)), 192,
    ⟨"vbmm_4"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 458752)) (.remainder .lane 2)) (.times .lane 262144)) (.map (.map (.map .lane (.quotient .lane 57344)) (.remainder .lane 8)) (.times .lane 32768))) (.map (.sub (.map .lane (.remainder .lane 448)) 0) (.times .lane 128))) (.map (.map .lane (.quotient .lane 448)) (.remainder .lane 128))) (.quotient .lane 32768)) (.remainder .lane 16)) (.times .lane 32768)) (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 458752)) (.remainder .lane 2)) (.times .lane 2048)) (.map (.map (.map .lane (.quotient .lane 57344)) (.remainder .lane 8)) (.times .lane 256))) (.sub (.map .lane (.remainder .lane 448)) 0)) (.remainder .lane 256)) (.times .lane 128))) (.map (.map .lane (.quotient .lane 448)) (.remainder .lane 128))),
    ⟨"vbmm_2"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 458752)) (.remainder .lane 2)) (.times .lane 262144)) (.map (.map (.map .lane (.quotient .lane 57344)) (.remainder .lane 8)) (.times .lane 32768))) (.map (.map (.map .lane (.quotient .lane 448)) (.remainder .lane 128)) (.times .lane 256))) (.sub (.map .lane (.remainder .lane 448)) 192)) (.quotient .lane 32768)) (.remainder .lane 16)) (.times .lane 32768)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 458752)) (.remainder .lane 2)) (.times .lane 262144)) (.map (.map (.map .lane (.quotient .lane 57344)) (.remainder .lane 8)) (.times .lane 32768))) (.map (.map (.map .lane (.quotient .lane 448)) (.remainder .lane 128)) (.times .lane 256))) (.sub (.map .lane (.remainder .lane 448)) 192)) (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 256))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 458752)) (.remainder .lane 2)) (.times .lane 262144)) (.map (.map (.map .lane (.quotient .lane 57344)) (.remainder .lane 8)) (.times .lane 32768))) (.map (.map (.map .lane (.quotient .lane 448)) (.remainder .lane 128)) (.times .lane 256))) (.sub (.map .lane (.remainder .lane 448)) 192)) (.remainder .lane 256)))⟩

private theorem exact_source :
    SelectionStage.code plan "vcat_4" 917504 = (Kernels.original.surfaceBody.drop 473).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < WitnessInput.bounds (Region.cast plan.leftSource) := by
  change (((((((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i % 448) - 0) * 128)) + ((i / 448) % 128)) / 32768) % 16) * 32768) + (((((((i / 458752) % 2) * 2048) + (((i / 57344) % 8) * 256)) + ((i % 448) - 0)) % 256) * 128)) + ((i / 448) % 128)) < WitnessInput.bounds "vbmm_4"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 32768) + (a2 % 256 * 128)) + a3 % 128) < 524288 := by omega
  exact (fit (((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i % 448) - 0) * 128)) + ((i / 448) % 128)) / 32768) (((((i / 458752) % 2) * 2048) + (((i / 57344) % 8) * 256)) + ((i % 448) - 0)) (i / 448)).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < WitnessInput.bounds (Region.cast plan.rightSource) := by
  change (((((((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i / 448) % 128) * 256)) + ((i % 448) - 192)) / 32768) % 16) * 32768) + (((((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i / 448) % 128) * 256)) + ((i % 448) - 192)) / 256) % 128) * 256)) + (((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i / 448) % 128) * 256)) + ((i % 448) - 192)) % 256)) < WitnessInput.bounds "vbmm_2"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 32768) + (a2 % 128 * 256)) + a3 % 256) < 524288 := by omega
  exact (fit (((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i / 448) % 128) * 256)) + ((i % 448) - 192)) / 32768) (((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i / 448) % 128) * 256)) + ((i % 448) - 192)) / 256) ((((((i / 458752) % 2) * 262144) + (((i / 57344) % 8) * 32768)) + (((i / 448) % 128) * 256)) + ((i % 448) - 192))).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 473).take 5) s t := by
  obtain ⟨t, ran, _⟩ := SelectionStage.execute (arithmetic rest) WitnessInput.bounds
    plan "vcat_4" 917504 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  exact ⟨t, pin ran exact_source⟩

#axiomsClean execute

attribute [local irreducible] Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vbmm_4" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 473).take 5) s t ∧ t.mem "vcat_4" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, readback⟩ := SelectionStage.execute (arithmetic rest) WitnessInput.bounds
    plan "vcat_4" 917504 s (by intro w; rfl) (by decide +kernel)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionSetup

namespace VeriTile.Triton.FP.HD256NonAbsorbScore

open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000
attribute [local irreducible] runOriginal0 runOriginal1 runOriginal2 runOriginal3

private theorem source_first :
    original0.surfaceBody = (widthOriginal0 131072).surfaceBody :=
  original0_shared.trans (congrArg ComputeKernel.surfaceBody widthOriginal0_exact.symm)

private theorem source_second :
    original1.surfaceBody = (widthOriginal1 256).surfaceBody :=
  original1_shared.trans (congrArg ComputeKernel.surfaceBody widthOriginal1_exact.symm)

#axiomsClean source_first
#axiomsClean source_second

theorem trace_first_scale (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 131072 ≤ b "parameter0") (output : 131072 ≤ b "vmul") :
    Trace (NonAbsorbWideScore.model primitive) b original0.surfaceBody s (runOriginal0 primitive 131072 s).val := by
  rw [source_first]
  exact ⟨(runOriginal0 primitive 131072 s).property,
    safeOriginal0 primitive 131072 s b input (Nat.le_refl _) output⟩

theorem trace_second_scale (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "parameter1") (output : 256 ≤ b "vmul_1") :
    Trace (NonAbsorbWideScore.model primitive) b original1.surfaceBody s (runOriginal1 primitive 256 s).val := by
  rw [source_second]
  exact ⟨(runOriginal1 primitive 256 s).property,
    safeOriginal1 primitive 256 s b input (Nat.le_refl _) output⟩

theorem trace_second_bias (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "vmul_1") (output : 256 ≤ b "vadd") :
    Trace (NonAbsorbWideScore.model primitive) b original2.surfaceBody s (runOriginal2 primitive 256 s).val := by
  have source : original2.surfaceBody = (widthOriginal2 256).surfaceBody :=
    original2_shared.trans (congrArg ComputeKernel.surfaceBody widthOriginal2_exact.symm)
  rw [source]
  exact ⟨(runOriginal2 primitive 256 s).property,
    safeOriginal2 primitive 256 s b input (Nat.le_refl _) output⟩

theorem trace_query_heads (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 524288 ≤ b "parameter2") (output : 524288 ≤ b "vmul_2") :
    Trace (projectionModel primitive) b original3.surfaceBody s (runOriginal3 primitive 524288 s).val := by
  have source : original3.surfaceBody = (widthOriginal3 524288).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal3_exact.symm
  rw [source]
  exact ⟨(runOriginal3 primitive 524288 s).property,
    safeOriginal3 primitive 524288 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_first_scale
#axiomsClean trace_second_scale
#axiomsClean trace_second_bias
#axiomsClean trace_query_heads

private theorem query_projection_matches :
    HD256NonAbsorbScore.queryProjection = NonAbsorbWideScore.queryProjection := rfl

theorem original_first_scale_words (primitive : Algebra Word) (s : State Word)
    (input : MemoryAs s "parameter0" 131072 (fun i => fp (queryProjection i))) :
    MemoryAs (runOriginal0 primitive 131072 s).val "vmul" 131072
      (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) := by
  rw [query_projection_matches] at input ⊢
  exact stageWordsOriginal0 primitive 131072 s (Nat.le_refl _) input

#axiomsClean original_first_scale_words

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

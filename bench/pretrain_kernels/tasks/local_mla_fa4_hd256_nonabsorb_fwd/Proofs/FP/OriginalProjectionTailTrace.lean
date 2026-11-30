import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionSetup

namespace VeriTile.Triton.FP.HD256NonAbsorbScore

open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

attribute [local irreducible] runOriginal4 runOriginal5 runOriginal6 runOriginal7 runOriginal8 runOriginal9

theorem trace_key_projection (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 163840 ≤ b "parameter3") (output : 163840 ≤ b "vmul_3") :
    Trace (NonAbsorbWideScore.model primitive) b original4.surfaceBody s
      (runOriginal4 primitive 163840 s).val := by
  have source : original4.surfaceBody = (widthOriginal4 163840).surfaceBody :=
    original4_shared.trans (congrArg ComputeKernel.surfaceBody widthOriginal4_exact.symm)
  rw [source]
  exact ⟨(runOriginal4 primitive 163840 s).property,
    safeOriginal4 primitive 163840 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_key_projection

theorem trace_key_bias (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "parameter4") (output : 256 ≤ b "vmul_4") :
    Trace (NonAbsorbWideScore.model primitive) b original5.surfaceBody s
      (runOriginal5 primitive 256 s).val := by
  have source : original5.surfaceBody = (widthOriginal5 256).surfaceBody :=
    original5_shared.trans (congrArg ComputeKernel.surfaceBody widthOriginal5_exact.symm)
  rw [source]
  exact ⟨(runOriginal5 primitive 256 s).property,
    safeOriginal5 primitive 256 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_key_bias

theorem trace_key_bias_shift (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 256 ≤ b "vmul_4") (output : 256 ≤ b "vadd_1") :
    Trace (NonAbsorbWideScore.model primitive) b original6.surfaceBody s
      (runOriginal6 primitive 256 s).val := by
  have source : original6.surfaceBody = (widthOriginal6 256).surfaceBody :=
    original6_shared.trans (congrArg ComputeKernel.surfaceBody widthOriginal6_exact.symm)
  rw [source]
  exact ⟨(runOriginal6 primitive 256 s).property,
    safeOriginal6 primitive 256 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_key_bias_shift

theorem trace_key_heads (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 917504 ≤ b "parameter5") (output : 917504 ≤ b "vmul_5") :
    Trace (projectionModel primitive) b original7.surfaceBody s
      (runOriginal7 primitive 917504 s).val := by
  have source : original7.surfaceBody = (widthOriginal7 917504).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal7_exact.symm
  rw [source]
  exact ⟨(runOriginal7 primitive 917504 s).property,
    safeOriginal7 primitive 917504 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_key_heads

theorem trace_output_weights (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 1048576 ≤ b "parameter6") (output : 1048576 ≤ b "vmul_6") :
    Trace (projectionModel primitive) b original8.surfaceBody s
      (runOriginal8 primitive 1048576 s).val := by
  have source : original8.surfaceBody = (widthOriginal8 1048576).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal8_exact.symm
  rw [source]
  exact ⟨(runOriginal8 primitive 1048576 s).property,
    safeOriginal8 primitive 1048576 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_output_weights

theorem trace_token_cast (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : 131072 ≤ b "vmul") (output : 131072 ≤ b "vto_copy") :
    Trace (NonAbsorbWideScore.model primitive) b original9.surfaceBody s
      (runOriginal9 primitive 131072 s).val := by
  have source : original9.surfaceBody = (widthOriginal9 131072).surfaceBody :=
    original9_shared.trans (congrArg ComputeKernel.surfaceBody widthOriginal9_exact.symm)
  rw [source]
  exact ⟨(runOriginal9 primitive 131072 s).property,
    safeOriginal9 primitive 131072 s b input (Nat.le_refl _) output⟩

#axiomsClean trace_token_cast

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

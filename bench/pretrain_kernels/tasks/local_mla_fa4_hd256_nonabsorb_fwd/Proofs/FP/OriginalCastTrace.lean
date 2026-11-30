import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original10Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original12Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original13Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original16ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original17ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] runOriginal10 runOriginal11 runOriginal12 runOriginal13 runOriginal14 runOriginal15 runOriginal16 runOriginal17

theorem trace_original_cast10 (primitive : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (readBound : 256 ≤ b "vadd")
    (writeBound : 256 ≤ b "vto_copy_1") :
    Trace (NonAbsorbWideScore.model primitive) b original10.surfaceBody s
      (runOriginal10 primitive 256 s).val := by
  have source : original10.surfaceBody = (widthOriginal10 256).surfaceBody :=
    original10_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal10_exact.symm)
  rw [source]
  exact ⟨(runOriginal10 primitive 256 s).property,
    safeOriginal10 primitive 256 s b readBound (by decide) writeBound⟩

#axiomsClean trace_original_cast10

theorem trace_original_cast11 (primitive : Algebra Word) (b : RegionName → Nat) (s10 : State Word)
    (readBound : 524288 ≤ b "vmul_2")
    (writeBound : 524288 ≤ b "vto_copy_2") :
    Trace (projectionModel primitive) b original11.surfaceBody s10
      (runOriginal11 primitive 524288 s10).val := by
  have source : original11.surfaceBody = (widthOriginal11 524288).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal11_exact.symm
  rw [source]
  exact ⟨(runOriginal11 primitive 524288 s10).property,
    safeOriginal11 primitive 524288 s10 b readBound (by decide) writeBound⟩

#axiomsClean trace_original_cast11

theorem trace_original_cast12 (primitive : Algebra Word) (b : RegionName → Nat) (s11 : State Word)
    (readBound : 163840 ≤ b "vmul_3")
    (writeBound : 163840 ≤ b "vto_copy_3") :
    Trace (NonAbsorbWideScore.model primitive) b original12.surfaceBody s11
      (runOriginal12 primitive 163840 s11).val := by
  have source : original12.surfaceBody = (widthOriginal12 163840).surfaceBody :=
    original12_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal12_exact.symm)
  rw [source]
  exact ⟨(runOriginal12 primitive 163840 s11).property,
    safeOriginal12 primitive 163840 s11 b readBound (by decide) writeBound⟩

#axiomsClean trace_original_cast12

theorem trace_original_cast13 (primitive : Algebra Word) (b : RegionName → Nat) (s12 : State Word)
    (readBound : 256 ≤ b "vadd_1")
    (writeBound : 256 ≤ b "vto_copy_4") :
    Trace (NonAbsorbWideScore.model primitive) b original13.surfaceBody s12
      (runOriginal13 primitive 256 s12).val := by
  have source : original13.surfaceBody = (widthOriginal13 256).surfaceBody :=
    original13_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal13_exact.symm)
  rw [source]
  exact ⟨(runOriginal13 primitive 256 s12).property,
    safeOriginal13 primitive 256 s12 b readBound (by decide) writeBound⟩

#axiomsClean trace_original_cast13

theorem trace_original_cast14 (primitive : Algebra Word) (b : RegionName → Nat) (s13 : State Word)
    (readBound : 917504 ≤ b "vmul_5")
    (writeBound : 917504 ≤ b "vto_copy_5") :
    Trace (projectionModel primitive) b original14.surfaceBody s13
      (runOriginal14 primitive 917504 s13).val := by
  have source : original14.surfaceBody = (widthOriginal14 917504).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal14_exact.symm
  rw [source]
  exact ⟨(runOriginal14 primitive 917504 s13).property,
    safeOriginal14 primitive 917504 s13 b readBound (by decide) writeBound⟩

#axiomsClean trace_original_cast14

theorem trace_original_cast15 (primitive : Algebra Word) (b : RegionName → Nat) (s14 : State Word)
    (readBound : 1048576 ≤ b "vmul_6")
    (writeBound : 1048576 ≤ b "vto_copy_6") :
    Trace (projectionModel primitive) b original15.surfaceBody s14
      (runOriginal15 primitive 1048576 s14).val := by
  have source : original15.surfaceBody = (widthOriginal15 1048576).surfaceBody :=
    congrArg ComputeKernel.surfaceBody widthOriginal15_exact.symm
  rw [source]
  exact ⟨(runOriginal15 primitive 1048576 s14).property,
    safeOriginal15 primitive 1048576 s14 b readBound (by decide) writeBound⟩

#axiomsClean trace_original_cast15

theorem trace_original_cast16 (primitive : Algebra Word) (b : RegionName → Nat) (s15 : State Word)
    (writeBound : 16384 ≤ b "vtriu") :
    Trace (NonAbsorbWideScore.model primitive) b original16.surfaceBody s15
      (runOriginal16 primitive 16384 s15).val := by
  have source : original16.surfaceBody = (widthOriginal16 16384).surfaceBody :=
    original16_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal16_exact.symm)
  rw [source]
  exact ⟨(runOriginal16 primitive 16384 s15).property,
    safeOriginal16 primitive 16384 s15 b (by decide) writeBound⟩

#axiomsClean trace_original_cast16

theorem trace_original_cast17 (primitive : Algebra Word) (b : RegionName → Nat) (s16 : State Word)
    (readBound : 16384 ≤ b "vtriu")
    (writeBound : 32768 ≤ b "vmasked_fill") :
    Trace (NonAbsorbWideScore.model primitive) b original17.surfaceBody s16
      (runOriginal17 primitive 32768 s16).val := by
  have source : original17.surfaceBody = (widthOriginal17 32768).surfaceBody :=
    original17_shared.trans (congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthOriginal17_exact.symm)
  rw [source]
  exact ⟨(runOriginal17 primitive 32768 s16).property,
    safeOriginal17 primitive 32768 s16 b readBound (by decide) writeBound⟩

#axiomsClean trace_original_cast17

end
end VeriTile.Triton.FP.HD256NonAbsorbScore

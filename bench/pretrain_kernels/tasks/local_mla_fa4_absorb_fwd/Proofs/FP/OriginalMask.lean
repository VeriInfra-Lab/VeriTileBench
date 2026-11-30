import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original16ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original17ScoreWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalMask

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open ProjectionPrelude (bounds bind_trace write_frame)
open NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

def writes : List (RegionName × Nat) := [("vtriu",16384),("vmasked_fill",32768)]

private theorem source : original16.surfaceBody ++ original17.surfaceBody =
    (Kernels.original.surfaceBody.drop 80).take 9 := rfl

attribute [local irreducible] runOriginal16 runOriginal17 in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds
      ((Kernels.original.surfaceBody.drop 80).take 9) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧ Frames writes s t := by
  let M := witnessRest (withKeyWidth rest)
  let mask := runOriginal16 M 16384 s
  let filled := runOriginal17 M 32768 mask.val
  have raw : Trace (model M) bounds original16.surfaceBody s mask.val := by
    rw [← widthOriginal16_exact]
    exact ⟨mask.property, safeOriginal16 M 16384 s bounds (by decide) (by decide +kernel)⟩
  have finish : Trace (model M) bounds original17.surfaceBody mask.val filled.val := by
    rw [← widthOriginal17_exact]
    exact ⟨filled.property, safeOriginal17 M 32768 mask.val bounds
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have data := stageWordsOriginal16 M 16384 s (by decide)
  have output := stageWordsOriginal17 M 32768 mask.val (by decide) data
  have frame : Frames writes s filled.val :=
    (write_frame (frameOriginal16 M 16384 s)).append
      (write_frame (frameOriginal17 M 32768 mask.val))
  exact ⟨filled.val, bind_trace (raw.concat finish) source, output, frame⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OriginalMask

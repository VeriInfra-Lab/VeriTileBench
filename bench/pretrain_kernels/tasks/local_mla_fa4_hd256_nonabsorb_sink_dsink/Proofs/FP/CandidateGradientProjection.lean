import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateGradientProjectionSource (names projectionCode source)
open CandidateGradientProjectionWords (readback_all)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceGradientProjection (prepare axes_ready evaluate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option pp.maxSteps 2400
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev caps := sourceBounds names limits

private theorem gradient_bound : 131072 ≤ caps "input1" := by decide +kernel
private theorem weights_bound : 1048576 ≤ caps "vto_copy_6" := by decide +kernel
private theorem result_bound : 524288 ≤ caps "vmm_5" := by decide +kernel

private theorem prepare_memory (M : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare M rows cols s).val.mem = s.mem := by
  unfold prepare
  rfl

attribute [local irreducible] prepare evaluate in
private theorem evaluate_zero (M : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weights : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) caps projectionCode s t ∧
      MemoryAs t "vmm_5" 524288 (fun _ => bf plus16) := by
  let a := prepare M 256 2048 s
  let axes := axes_ready M 256 2048 s
  let t := evaluate M 256 2048 a.val axes
  have initial : Trace (model M) caps (ReferenceGradientProjection.axesCode 256 2048) s a.val :=
    ⟨a.property, ReferenceGradientProjection.prepare_safe M 256 2048 s caps⟩
  have work : Trace (model M) caps (ReferenceGradientProjection.bodyCode 256 2048) a.val t.val :=
    ⟨t.property, ReferenceGradientProjection.evaluate_safe M 256 2048 a.val axes caps
      (by decide) (by decide) gradient_bound weights_bound result_bound⟩
  have ran : Trace (model M) caps projectionCode s t.val :=
    pin (initial.concat work) (ReferenceGradientProjection.partition 256 2048).symm
  have gradientAtAxes : MemoryAs a.val "input1" 131072 (fun _ => bf plus16) := fun i live =>
    (congrFun (congrFun (prepare_memory M 256 2048 s) "input1") i).trans (gradient i live)
  have weightsAtAxes : MemoryAs a.val "vto_copy_6" 1048576 (fun _ => bf plus16) := fun i live =>
    (congrFun (congrFun (prepare_memory M 256 2048 s) "vto_copy_6") i).trans (weights i live)
  have measured : MemoryAs t.val "vmm_5" 524288 (fun _ => bf plus16) :=
    readback_all M a.val axes gradientAtAxes weightsAtAxes
  exact ⟨t.val, ran, measured⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) limits ((Kernels.candidate.surfaceBody.drop 398).take 8) s t ∧
      MemoryAs t "candidate_vmm_4" 524288 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  have g : MemoryAs seed "input1" 131072 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "input1") (by decide +kernel) gradient
  have w : MemoryAs seed "vto_copy_6" 1048576 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "vto_copy_6") (by decide +kernel) weight
  obtain ⟨t, ran, output⟩ := evaluate_zero M seed g w
  exact ⟨relabel names t, source.transfer_trace (model M) limits s t ran.ran ran.safe,
    target_memory (names := names) (target := "candidate_vmm_4") (by decide +kernel) output⟩

#axiomsClean evaluate_zero
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateGradientProjection

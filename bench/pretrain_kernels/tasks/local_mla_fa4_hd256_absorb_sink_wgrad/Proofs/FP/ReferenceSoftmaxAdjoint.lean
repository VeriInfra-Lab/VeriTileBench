import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSoftmaxAdjointWords.Source

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSoftmaxAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (backend)
open ReferenceBackwardSource.SoftmaxAdjoint (names transport)
open ReferenceProbabilities (arithmetic)
open ReferenceSoftmaxAdjointWords (source_steps)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 150000

private abbrev part := (Kernels.original.surfaceBody.drop 359).take 15
private abbrev limits := WitnessInput.bounds

private theorem input_cell (s : State Word) :
    (relabel names.symm s).mem "vsoftmax" 0 = s.mem "vsoftmax" 0 := rfl

private theorem output_cell (s : State Word) :
    (relabel names s).mem "vto_copy_26" 0 = s.mem "vto_copy_26" 0 := rfl

attribute [local irreducible] relabel Kernels.original in
private theorem execute_primitive (prim : Algebra Word) (s : State Word)
    (probability : s.mem "vsoftmax" 0 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (backend prim) limits part s t ∧
      t.mem "vto_copy_26" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, result⟩ := source_steps prim (relabel names.symm s)
    ((input_cell s).trans probability)
  exact ⟨relabel names t, transport (backend prim) s t ran, (output_cell t).trans result⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (probability : s.mem "vsoftmax" 0 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (arithmetic rest) limits part s t ∧
      t.mem "vto_copy_26" 0 = bf (FP.Value.qNaN .bf16) :=
  execute_primitive (ReferenceOutput.primitive (withKeyWidth rest)) s probability

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSoftmaxAdjoint

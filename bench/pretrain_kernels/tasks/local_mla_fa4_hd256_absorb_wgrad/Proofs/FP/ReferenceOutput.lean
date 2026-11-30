import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceOutputSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceOutput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceExecution (output_from_scaled)
open ReferenceOutputSource.WeightOutput (names transport)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 400000

private abbrev target := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem suffix_layout : (target.drop 354).take 5 ++ (target.drop 359).take 21 = target.drop 354 := rfl

private theorem scaled_input (s : State Word) :
    (relabel names.symm s).mem "vmul_21" 0 = s.mem "vmul_20" 0 := rfl

private theorem output_cell (s : State Word) : (relabel names s).mem "out" 0 = s.mem "out" 0 := rfl

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : s.mem "vto_copy_24" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (target.drop 354) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, scale, scaled⟩ := ReferenceTailScale.execute rest s input
  obtain ⟨t, output, result⟩ := output_from_scaled rest (relabel names.symm a) ((scaled_input a).trans scaled)
  have tail := transport (arithmetic rest) a t output
  exact ⟨relabel names t, suffix_layout ▸ scale.concat tail, (output_cell t).trans result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceOutput

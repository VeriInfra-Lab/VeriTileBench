import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceBackwardBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 2300000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (start count : Nat) := (body.drop start).take count

private theorem bridge_frame :
    (slice 313 5 ++ slice 318 21).all (avoids "vsoftmax") = Bool.true := by decide +kernel

private theorem tail_layout :
    slice 297 16 ++ ((slice 313 5 ++ slice 318 21) ++ (slice 339 15 ++ body.drop 354)) =
      body.drop 297 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, first, scores, _⟩ := ReferenceAttention.execute rest s input
  obtain ⟨b, normalization, probabilities⟩ := ReferenceNormalization.execute rest a scores
  obtain ⟨c, castRun, _⟩ := ReferenceProbabilityCast.execute rest b probabilities
  obtain ⟨d, bridge⟩ := ReferenceBackwardBridge.execute rest c
  have middle := castRun.concat bridge
  have probability : d.mem "vsoftmax" 0 = fp nan32 :=
    (preserved (arithmetic rest) "vsoftmax" 0 _ bridge_frame b d middle.ran).trans
      (probabilities 0 (by decide))
  obtain ⟨e, derivative, gradient⟩ := ReferenceSoftmaxAdjoint.execute rest d probability
  obtain ⟨t, output, result⟩ := ReferenceOutput.execute rest e gradient
  have tail := pin (normalization.concat (middle.concat (derivative.concat output))) tail_layout
  exact ⟨t, concatenate_tail (body := body) first tail, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceExecution

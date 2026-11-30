import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateBackwardSource.Earlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateBackwardSource.Later
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateBackwardSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateBackwardSource.Weight
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackwardSource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 16000000

private theorem read_inputs {s : State Word} (known : CandidateForward.Ready s) :
    local_mla_fa4_absorb_wgrad.CandidateForward.Ready (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) known.query,
   source_memory (names := names) (by decide +kernel) known.key,
   source_memory (names := names) (by decide +kernel) known.upstream,
   source_memory (names := names) (by decide +kernel) known.values,
   source_memory (names := names) (by decide +kernel) known.joinedValues,
   source_memory (names := names) (by decide +kernel) known.normalizers,
   source_memory (names := names) (by decide +kernel) known.latentKey⟩

private theorem weight_layout :
    slice donorBody 654 4 ++ (slice donorBody 658 4 ++ (slice donorBody 662 5 ++ slice donorBody 667 4)) =
      slice donorBody 654 17 := rfl

attribute [local irreducible] local_mla_fa4_absorb_wgrad.Kernels.candidate in
private theorem weight_gradient (rest : Algebra Word) (s : State Word)
    (ready : local_mla_fa4_absorb_wgrad.CandidateBackward.Ready s) :
    ∃ t, Trace (backend rest) former (slice donorBody 654 17) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨a, keyRun, key⟩ := local_mla_fa4_absorb_wgrad.CandidateWeightTileWords.execute rest .key s ready.key ready.latentKey
  obtain ⟨b, valueRun, value⟩ := local_mla_fa4_absorb_wgrad.CandidateWeightTileWords.execute rest .value a
    (keep keyRun (by decide +kernel) ready.value) (keep keyRun (by decide +kernel) ready.latentKey)
  obtain ⟨c, pack, packed⟩ := local_mla_fa4_absorb_wgrad.CandidateWeightPack.execute rest b
    (keep valueRun (by decide +kernel) key) value
  obtain ⟨t, store, word⟩ :=
    local_mla_fa4_absorb_wgrad.CandidateGradientOutputStore.execute M c plus16 (packed 0 (by decide))
  exact ⟨t, pin (keyRun.concat (valueRun.concat (pack.concat store))) weight_layout, word⟩

private theorem donor_layout :
    slice donorBody 426 109 ++ (slice donorBody 535 109 ++ (slice donorBody 644 10 ++ slice donorBody 654 17)) =
      slice donorBody 426 245 := rfl

private theorem donor_execution :
    slice donorBody 426 228 ++ slice donorBody 654 17 = slice donorBody 426 245 := rfl

private theorem target_layout :
    slice targetBody 456 109 ++ (slice targetBody 565 109 ++ (slice targetBody 674 10 ++ slice targetBody 684 17)) =
      targetBody.drop 456 := rfl

attribute [local irreducible] Kernels.candidate relabel in
private theorem tail (rest : Algebra Word) (s : State Word) (input : CandidateForward.Ready s) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 456) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  let seed := relabel names.symm s
  obtain ⟨a, gradient, ready⟩ := local_mla_fa4_absorb_wgrad.CandidateBackward.execute rest seed (read_inputs input)
  obtain ⟨b, weight, word⟩ := weight_gradient rest a ready
  have model := pin (gradient.concat weight) donor_execution
  have binding := join CandidateBackwardSource.Earlier.correspondence
    (join CandidateBackwardSource.Later.correspondence
      (join CandidateBackwardSource.Join.correspondence CandidateBackwardSource.Weight.correspondence))
  have caps := append (CandidateBackwardSource.Earlier.bounded M)
    (append (CandidateBackwardSource.Later.bounded M)
      (append (CandidateBackwardSource.Join.bounded M) (CandidateBackwardSource.Weight.bounded M)))
  have exactCode : ProgramCorrespondence names (slice donorBody 426 245) (targetBody.drop 456) := by
    rw [← donor_layout, ← target_layout]
    exact binding
  have valid : Transfers M former (sourceBounds names limits) (slice donorBody 426 245) := by
    rw [← donor_layout]
    exact caps
  exact ⟨relabel names b, transfer M _ _ s b exactCode valid model, (relabel_mem names b "out" 0).trans word⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, forward, ready⟩ := CandidateForward.execute rest s inputs sinkInput gradient
  obtain ⟨t, gradientRun, word⟩ := tail rest a ready
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 456) forward gradientRun, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.CandidateExecution

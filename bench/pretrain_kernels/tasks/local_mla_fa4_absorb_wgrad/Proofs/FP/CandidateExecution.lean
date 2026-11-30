import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateWeightTileWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateWeightPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateGradientOutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27500
set_option maxHeartbeats 14000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem layout :
    slice 654 4 ++ (slice 658 4 ++ (slice 662 5 ++ slice 667 4)) = body.drop 654 := rfl

attribute [local irreducible] Kernels.candidate in
private theorem finish (rest : Algebra Word) (s : State Word) (ready : CandidateBackward.Ready s) :
    ∃ t, Trace (backend rest) limits (body.drop 654) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, keyRun, key⟩ := CandidateWeightTileWords.execute rest .key s ready.key ready.latentKey
  obtain ⟨b, valueRun, value⟩ := CandidateWeightTileWords.execute rest .value a
    (keep keyRun (by decide +kernel) ready.value) (keep keyRun (by decide +kernel) ready.latentKey)
  obtain ⟨c, pack, packed⟩ := CandidateWeightPack.execute rest b
    (keep valueRun (by decide +kernel) key) value
  obtain ⟨t, store, word⟩ := CandidateGradientOutputStore.execute (backend rest) c plus16 (packed 0 (by decide))
  exact ⟨t, pin (keyRun.concat (valueRun.concat (pack.concat store))) layout, word⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, forward, ready⟩ := CandidateForward.execute rest s inputs gradient
  obtain ⟨b, backward, gradients⟩ := CandidateBackward.execute rest a ready
  obtain ⟨t, stored, word⟩ := finish rest b gradients
  have throughBackward := concatenate_prefix (body := body) (offset := 426) (count := 228) forward backward
  exact ⟨t, concatenate_tail (body := body) (offset := 654) throughBackward stored, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateExecution

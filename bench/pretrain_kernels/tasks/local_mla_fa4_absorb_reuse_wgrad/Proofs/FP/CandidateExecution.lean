import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateTailSource.Tail
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateTailSource (slice donorBody targetBody former limits names)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 17500000

abbrev backend := local_mla_fa4_absorb_dx.CandidateScores.backend

open local_mla_fa4_absorb_wgrad
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)

private theorem layout :
    slice donorBody 654 4 ++ (slice donorBody 658 4 ++ (slice donorBody 662 5 ++ slice donorBody 667 4)) = donorBody.drop 654 := rfl

attribute [local irreducible] Kernels.candidate in
private theorem numeric (rest : Algebra Word) (s : State Word) (ready : local_mla_fa4_absorb_wgrad.CandidateBackward.Ready s) :
    ∃ t, Trace (backend rest) former (donorBody.drop 654) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, keyRun, key⟩ := CandidateWeightTileWords.execute rest .key s ready.key ready.latentKey
  obtain ⟨b, valueRun, value⟩ := CandidateWeightTileWords.execute rest .value a
    (keep keyRun (by decide +kernel) ready.value) (keep keyRun (by decide +kernel) ready.latentKey)
  obtain ⟨c, pack, packed⟩ := CandidateWeightPack.execute rest b
    (keep valueRun (by decide +kernel) key) value
  obtain ⟨t, store, word⟩ := CandidateGradientOutputStore.execute (backend rest) c plus16 (packed 0 (by decide))
  exact ⟨t, pin (keyRun.concat (valueRun.concat (pack.concat store))) layout, word⟩

private theorem donor_layout : slice donorBody 654 17 = donorBody.drop 654 := rfl
private theorem target_layout : slice targetBody 716 17 = targetBody.drop 716 := rfl

attribute [local irreducible] relabel Kernels.candidate in
private theorem output (rest : Algebra Word) (s : State Word)
    (gradient : CandidateBackward.Joined s)
    (latent : MemoryAs s "candidate_vto_copy_20" 131072 (fun _ => bf keyLatent)) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 716) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨t, ran, word⟩ := numeric rest (relabel names.symm s)
    ⟨source_memory (names := names) (by decide +kernel) gradient.key,
      source_memory (names := names) (by decide +kernel) gradient.value,
      source_memory (names := names) (by decide +kernel) latent⟩
  have exactTail := CandidateTailSource.Tail.transport M s t (donor_layout.symm ▸ ran)
  exact ⟨relabel names t, target_layout ▸ exactTail, (relabel_mem names t "out" 0).trans word⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) (gradient : CandidateProjections.Previous s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let config := rest
  obtain ⟨a, prep, initial, prepared⟩ := CandidatePreparation.execute config s input
  obtain ⟨b, attended, heads, logs⟩ := CandidateAttention.execute config a prepared
  have remaining : CandidatePreparation.Setup b :=
    ⟨keep attended (by decide +kernel) initial.queryHeads,
      keep attended (by decide +kernel) initial.queryRotary,
      keep attended (by decide +kernel) initial.latentKey,
      keep attended (by decide +kernel) initial.keyRotary,
      keep attended (by decide +kernel) initial.rawKey,
      keep attended (by decide +kernel) initial.keyWeight,
      keep attended (by decide +kernel) initial.outputWeight⟩
  obtain ⟨c, projections, operands⟩ := CandidateProjections.execute config b remaining
    (keep attended (by decide +kernel) (keep prep (by decide +kernel) gradient))
  obtain ⟨d, adjoints, adjoint⟩ := CandidateBackward.execute config c operands
    (keep projections (by decide +kernel) heads) (keep projections (by decide +kernel) logs)
  have throughAttention := concatenate_prefix (body := targetBody) (offset := 260) (count := 202) prep attended
  have throughProjection := concatenate_prefix (body := targetBody) (offset := 462) (count := 26)
    throughAttention projections
  have done := concatenate_prefix (body := targetBody) (offset := 488) (count := 228) throughProjection adjoints
  have afterPrep := attended.concat (projections.concat adjoints)
  obtain ⟨t, finished, word⟩ := output rest d adjoint (keep afterPrep (by decide +kernel) initial.latentKey)
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 716) done finished, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateExecution

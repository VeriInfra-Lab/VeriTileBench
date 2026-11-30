import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseQueryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateStart

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseQueryComputation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection (executeWordsCandidate26)
open local_mla_fa4_absorb_fwd
open ProjectionPrelude (bounds keep write_frame)
open NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs Prepared)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseQueryPrefix (Rotated)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

abbrev body := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
abbrev slice (offset count : Nat) := (body.drop offset).take count
abbrev backend (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

private theorem layout :
    slice 80 57 ++ (slice 137 8 ++ (slice 145 41 ++ (slice 186 35 ++ slice 221 35))) =
      slice 80 176 := rfl

structure Ready (s : State Word) : Prop where
  rotation : Rotated "candidate_" "candidate_vto_copy_19" s
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else
      VeriTile.Triton.FP.PermutePair.plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288
    (fun i => bf (local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseGradientProjection.projectedWeight i))

theorem execute (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s) :
    ∃ t, Trace (backend rest) bounds (slice 80 176) s t ∧ Ready t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryCandidate.execute rest s
    input.queryWeight input.queryGain input.queryHeads input.tokens
  have keyProjection : MemoryAs s "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have word := input.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using word
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using word
  obtain ⟨k, keyRun, keySaved, latent⟩ := executeWordsCandidate26 M bounds q
    (keep queryFrame (by decide) input.tokens) (keep queryFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("candidate_vmm_2", 147456)] q k := write_frame keySaved
  obtain ⟨n, normRun, norm, normFrame⟩ := KeyNormalization.candidate rest k latent
    (keep (queryFrame.append keyFrame) (by decide) input.keyGain)
  have normalizedFrame := keyFrame.append normFrame
  obtain ⟨a, qr, qRot, qSaved⟩ := QueryRotary.candidate rest n (keep normalizedFrame (by decide) query)
  obtain ⟨t, kr, kRot, kSaved⟩ := KeyRotary.candidate rest a
    (keep (normFrame.append qSaved) (by decide) latent)
  have rotationFrame := qSaved.append kSaved
  have tail := normalizedFrame.append rotationFrame
  have whole := queryFrame.append tail
  refine ⟨t, pin (queryRun.concat (keyRun.concat (normRun.concat (qr.concat kr)))) layout,
    ⟨⟨keep tail (by decide) query, keep kSaved (by decide) qRot, kRot,
      keep rotationFrame (by decide) norm, keep (normFrame.append rotationFrame) (by decide) latent⟩,
      keep whole (by decide) input.keyHeads, keep whole (by decide) input.outputWeight⟩⟩

theorem throughRotation (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds (body.take 256) s t ∧ Ready t := by
  obtain ⟨a, front, prepared⟩ := SparseCandidateStart.prepare (withKeyWidth rest) s input
  obtain ⟨t, tail, words⟩ := execute rest a prepared
  have split : body.take 80 ++ slice 80 176 = body.take 256 := by
    change body.take 80 ++ (body.drop 80).take 176 = body.take (80 + 176)
    rw [List.take_add]
  exact ⟨t, pin (front.concat tail) split, words⟩

attribute [local irreducible] relabel in
theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds
      (local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.candidate.surfaceBody.take 256) s t ∧
      Ready (relabel CandidateOverflowPrefix.names.symm t) := by
  let names := CandidateOverflowPrefix.names
  have initial : Inputs (relabel names.symm s) :=
    ⟨source_memory (names := names) (by decide +kernel) input.wq,
      source_memory (names := names) (by decide +kernel) input.gq,
      source_memory (names := names) (by decide +kernel) input.projQ,
      source_memory (names := names) (by decide +kernel) input.wk,
      source_memory (names := names) (by decide +kernel) input.gk,
      source_memory (names := names) (by decide +kernel) input.projK,
      source_memory (names := names) (by decide +kernel) input.wo,
      source_memory (names := names) (by decide +kernel) input.tokens⟩
  obtain ⟨t, ran, words⟩  := throughRotation rest _ initial
  have actual := CandidateOverflowPrefix.Block.transport (backend rest) s t ran
  exact ⟨relabel names t, actual, (relabel_inverse names.symm t).symm ▸ words⟩

#axiomsClean execute
#axiomsClean throughRotation
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseQueryComputation

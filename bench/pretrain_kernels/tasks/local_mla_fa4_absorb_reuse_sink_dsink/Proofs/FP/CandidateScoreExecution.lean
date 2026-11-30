import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateScoreBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidateSecondBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidateSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateScoreExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateSecondBounds (safe)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private abbrev names := CandidateSource.forwardFirstNames
private abbrev limits := ReferenceTransport.bounds
private abbrev configured (rest : Algebra Word) :=
  withBf16Sums (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog rest)

private theorem moveInputs {s : State Word} (p : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (by decide +kernel) p.wq, source_memory (by decide +kernel) p.gq,
    source_memory (by decide +kernel) p.projQ, source_memory (by decide +kernel) p.wk,
    source_memory (by decide +kernel) p.gk, source_memory (by decide +kernel) p.projK,
    source_memory (by decide +kernel) p.wo, source_memory (by decide +kernel) p.tokens⟩

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbed : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord
  latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)

attribute [local irreducible] Kernels.candidate relabel in
theorem first (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits (Kernels.candidate.surfaceBody.take 329) s t ∧ Ready t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) := by
  obtain ⟨t, ran, packed, scores⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidatePreparation.prepare (configured rest)
      (relabel names.symm s) (moveInputs inputs) (source_memory (by decide +kernel) sink)
  refine ⟨relabel names t, CandidateScoreBounds.first (backend rest) s t ran, ?_,
    target_memory (names := names) (by decide +kernel) scores⟩
  exact ⟨target_memory (by decide +kernel) packed.query,
    target_memory (by decide +kernel) packed.key, target_memory (by decide +kernel) packed.absorbed,
    target_memory (by decide +kernel) packed.latent, target_memory (by decide +kernel) packed.keyHeads,
    target_memory (by decide +kernel) packed.outputWeights, target_memory (by decide +kernel) packed.sink⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem second (rest : Algebra Word) (s : State Word) (ready : Ready s) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop 374).take 59) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) := by
  let outer := CandidateSource.forwardSecondNames
  let inner := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateTailBinding.secondScoreNames
  let before := relabel outer.symm s
  let seed := relabel inner.symm before
  let modelRest := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.before_key_width (configured rest)
  obtain ⟨t, ran, written, _⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateSecond.masked modelRest seed
      (source_memory (names := inner) (target := "candidate_vcat") (by decide +kernel)
        (source_memory (names := outer) (source := "candidate_vcat") (by decide +kernel) ready.query))
      (source_memory (names := inner) (target := "candidate_vcat_1") (by decide +kernel)
        (source_memory (names := outer) (source := "candidate_vcat_1") (by decide +kernel) ready.key))
      (source_memory (names := inner) (target := "candidate_vbmm") (by decide +kernel)
        (source_memory (names := outer) (source := "candidate_vbmm") (by decide +kernel) ready.absorbed))
      (source_memory (names := inner) (target := "candidate_vto_copy_21") (by decide +kernel)
        (source_memory (names := outer) (source := "candidate_vto_copy_21") (by decide +kernel) ready.latent))
  have atForward :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateTailBinding.secondScore.transfer_trace
      (backend rest) VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.WitnessInput.bounds before t
      ran.ran (safe (backend rest) seed ran.safe)
  exact ⟨relabel outer (relabel inner t), CandidateScoreBounds.second (backend rest) s _ atForward,
    target_memory (names := outer) (source := "candidate_vmasked_fill_3") (by decide +kernel)
      (target_memory (names := inner) (target := "candidate_vmasked_fill_3") (by decide +kernel) written)⟩

#axiomsClean moveInputs
#axiomsClean first
#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateScoreExecution

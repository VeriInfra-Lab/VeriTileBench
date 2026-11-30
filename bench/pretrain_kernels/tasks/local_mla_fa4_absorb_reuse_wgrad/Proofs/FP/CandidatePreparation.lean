import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidatePreparedSource.Stage00
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidatePreparedSource.Stage01
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidatePreparedSource.Stage02
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidatePreparedSource.Stage03
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Absorb
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateRotaryAndAbsorption
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidatePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_dx.CandidateScores (argument backend)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open CandidatePreparedSource (donorBody targetBody limits former slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 10000000

abbrev Setup := local_mla_fa4_absorb_wgrad.CandidateRotary.Ready
private abbrev forward := CandidateForwardSource.names

private theorem bound_layout (p : List ComputeStmt) :
    slice p 0 64 ++ (slice p 64 64 ++ (slice p 128 64 ++ slice p 192 64)) = p.take 256 := by
  unfold slice
  simp only [List.drop_zero]
  rw [← List.drop_drop (i := 64) (j := 128), ← List.take_add,
    ← List.drop_drop (i := 64) (j := 64), ← List.take_add, ← List.take_add]

private theorem source : donorBody.take 256 = targetBody.take 256 := rfl

private theorem transfers (M : Algebra Word) : Transfers M former limits (donorBody.take 256) := by
  rw [← bound_layout donorBody]
  exact append (CandidatePreparedSource.Stage00.bounded M)
    (append (CandidatePreparedSource.Stage01.bounded M)
      (append (CandidatePreparedSource.Stage02.bounded M) (CandidatePreparedSource.Stage03.bounded M)))

namespace CandidateAdapted

open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.PermutePair (plus16)

structure Prepared (s : State Word) : Prop where
  queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord
  keyLatent : MemoryAs s "candidate_vto_copy_20" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_16" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

end CandidateAdapted

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 260) s t ∧
      Setup t ∧ CandidateAdapted.Prepared t := by
  let M := backend rest
  let engine := witnessRest (withKeyWidth (argument rest))
  obtain ⟨a, run, setup⟩ := local_mla_fa4_absorb_wgrad.CandidateRotary.execute rest s inputs
  have before : Trace M former (donorBody.take 256) s a := run
  have prepared : Trace M limits (targetBody.take 256) s a :=
    source ▸ (show Trace M limits (donorBody.take 256) s a from
      ⟨before.ran, trace M former limits _ (transfers M) s before.safe⟩)
  obtain ⟨b, absorbed, values, _⟩ := AbsorbedQuery.execute engine CandidateForwardSource.former
    (relabel forward.symm a)
    (source_memory (names := forward) (by decide +kernel) setup.queryHeads)
    (source_memory (names := forward) (by decide +kernel) setup.keyWeight)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have after := CandidateForwardSource.Absorb.transport M a b absorbed
  have data : Setup (relabel forward b) :=
    ⟨keep after (by decide +kernel) setup.queryHeads, keep after (by decide +kernel) setup.queryRotary,
      keep after (by decide +kernel) setup.latentKey, keep after (by decide +kernel) setup.keyRotary,
      keep after (by decide +kernel) setup.rawKey, keep after (by decide +kernel) setup.keyWeight,
      keep after (by decide +kernel) setup.outputWeight⟩
  exact ⟨relabel forward b, concatenate_prefix (body := targetBody) (offset := 256) (count := 4) prepared after,
    data,

    ⟨data.queryRotary, data.keyRotary,
      target_memory (names := forward) (by decide +kernel) values,
      data.latentKey, data.keyWeight, data.outputWeight⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidatePreparation

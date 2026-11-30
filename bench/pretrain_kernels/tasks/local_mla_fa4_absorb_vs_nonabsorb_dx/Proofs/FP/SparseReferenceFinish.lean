import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseSavedReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceHeadGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceTailSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceFinish

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open SparseSavedReadback (Port)

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 10000000
attribute [local irreducible] relabel

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
abbrev backend := local_mla_fa4_absorb_dx.CandidateExecution.backend

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  let args := withBf16Add (withBf16Negate (withLiterals rest))
  obtain ⟨a, front, grads⟩ := SparseReferenceHeadGradient.original (withLiterals rest) s input dy
  have snapshot := SparseSavedReadback.before_tail args .original s a input front
  let names := SparseReferenceTailSource.names
  let seed := relabel names.symm a
  have values : SparseSavedReadback.Snapshot "candidate_" seed := by
    intro p
    exact source_memory (names := names) (by cases p <;> decide +kernel) (snapshot p)
  have saved := SparseSavedReadback.toDonor values
  have actual : local_mla_fa4_absorb_dx.CandidateGradientTail.Gradients seed :=
    ⟨source_memory (names := names) (by decide +kernel) grads.heads,
     source_memory (names := names) (by decide +kernel) grads.key,
     source_memory (names := names) (by decide +kernel) grads.query⟩
  obtain ⟨u, donor, value⟩ := local_mla_fa4_absorb_dx.CandidateGradientTail.execute rest seed saved actual
  have tail := SparseReferenceTailSource.execute (backend rest) a u donor
  have atOut : names.regions ("out" : RegionName) = "out" := by decide +kernel
  have read : (relabel names u).mem "out" 0 = bf plus16 := by
    rw [← atOut, relabel_mem]
    exact value
  exact ⟨relabel names u, concatenate_tail (body := body) (offset := 662) front tail, read⟩

#axiomsClean original
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceFinish

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparseLateValueAdjoint.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparseEarlyValueAdjoint.Block

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceValueAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open SparseReferenceValueDots (Half result)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 9500000
attribute [local irreducible] relabel

private def names : Half → Renaming
  | .earlier => ReferenceSparseEarlyValueAdjoint.names
  | .later => ReferenceSparseLateValueAdjoint.names

def first : Half → Nat
  | .earlier => 438
  | .later => 386

def weights : Half → RegionName
  | .earlier => "vto_copy_23"
  | .later => "vto_copy_26"

def output : Half → RegionName
  | .earlier => "vbmm_9"
  | .later => "vbmm_6"

theorem execute (M : Algebra Word) (half : Half) (s : State Word)
    (narrow : MemoryAs s (weights half) 131072 (fun i => bf (word i)))
    (dy : MemoryAs s "vmm_4" 262144 (fun i => bf (SparseGradientProjection.projectedGradient i))) :
    ∃ t, Trace (model M) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop (first half)).take 4) s t ∧
      MemoryAs t (output half) 131072 (fun i => bf (result half i)) := by
  let map := names half
  have probabilityName : map.regions half.weights = weights half := by cases half <;> decide +kernel
  have gradientName : map.regions "candidate_vmm_4" = "vmm_4" := by cases half <;> decide +kernel
  obtain ⟨t, ran, words⟩ := SparseReferenceValueDots.execute M half (relabel map.symm s)
    (source_memory (names := map) probabilityName narrow)
    (source_memory (names := map) gradientName dy)
  have actual : Trace (model M) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop (first half)).take 4) s (relabel map t) := by
    cases half
    · exact ReferenceSparseLateValueAdjoint.Block.transport _ s t ran
    · exact ReferenceSparseEarlyValueAdjoint.Block.transport _ s t ran
  have dest : map.regions half.output = output half := by cases half <;> decide +kernel
  exact ⟨relabel map t, actual, target_memory (names := map) dest words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceValueAdjoint

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.SharedGeometry
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceMaskTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.Mask

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceMask

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 11000000

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) ProjectionPrefix.bounds ((Kernels.original.surfaceBody.drop 144).take 38) s t ∧
      MemoryAs t "vwhere" 128 (fun i => bf (oldCausalWord i)) := by
  let names := local_mla_fa4_nonabsorb_varlen_fwd.ReferenceSource.names
  obtain ⟨t, ran, data⟩ := local_mla_fa4_nonabsorb_varlen_fwd.ReferenceMaskTransfer.execute rest (relabel names.symm s)
  have before := local_mla_fa4_nonabsorb_varlen_fwd.ReferenceSource.Mask.transport (backend rest) s t ran
  exact ⟨relabel names t, SharedGeometry.Original.maskTransfer _ _ _ before,
    target_memory (names := names) (by decide +kernel) data⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceMask

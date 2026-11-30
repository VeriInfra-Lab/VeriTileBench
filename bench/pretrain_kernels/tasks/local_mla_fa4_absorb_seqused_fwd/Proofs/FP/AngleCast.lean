import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.NarrowCast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.AngleCast

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive backend)
open NarrowCast (code names)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

theorem reference_cosine :
    ProgramCorrespondence (names 27) (code 18432 "vindex" "vto_copy_14" Bool.true).surfaceBody
      ((Kernels.original.surfaceBody.drop 134).take 5) := by
  prove_register_correspondence

theorem reference_sine :
    ProgramCorrespondence (names 28) (code 18432 "vindex_1" "vto_copy_15" Bool.true).surfaceBody
      ((Kernels.original.surfaceBody.drop 139).take 5) := by
  prove_register_correspondence

#axiomsClean reference_cosine
#axiomsClean reference_sine
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.AngleCast

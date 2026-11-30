import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource.Part10

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice names)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

theorem corresponds : ProgramCorrespondence names (slice donor 360 40) (slice target 360 40) := by
  prove_position_correspondence

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 360 40) := by
  have capacityAt := capacity
  prove_bound_transfer capacityAt

#axiomsClean corresponds
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource.Part10

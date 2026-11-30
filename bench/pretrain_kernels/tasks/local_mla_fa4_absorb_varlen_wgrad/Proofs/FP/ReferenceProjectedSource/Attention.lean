import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceProjectedSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceProjectedSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Attention

private theorem binding0 : ProgramCorrespondence names (slice donor 309 16) (slice target 296 16) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 309 16) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 325 16) (slice target 312 16) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 325 16) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 341 16) (slice target 328 16) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 341 16) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 357 16) (slice target 344 16) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 357 16) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 373 16) (slice target 360 16) := by
  prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 373 16) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names (slice donor 389 16) (slice target 376 16) := by
  prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 389 16) := by
  prove_bound_transfer capacity

private theorem binding6 : ProgramCorrespondence names (slice donor 405 16) (slice target 392 16) := by
  prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 405 16) := by
  prove_bound_transfer capacity

private theorem binding7 : ProgramCorrespondence names (slice donor 421 3) (slice target 408 3) := by
  prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 421 3) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 309 16 ++ (slice donor 325 16 ++ (slice donor 341 16 ++ (slice donor 357 16 ++ (slice donor 373 16 ++ (slice donor 389 16 ++ (slice donor 405 16 ++ (slice donor 421 3))))))) = slice donor 309 115 := rfl

private theorem target_layout :
    slice target 296 16 ++ (slice target 312 16 ++ (slice target 328 16 ++ (slice target 344 16 ++ (slice target 360 16 ++ (slice target 376 16 ++ (slice target 392 16 ++ (slice target 408 3))))))) = slice target 296 115 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 309 115) (slice target 296 115) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (binding7)))))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 309 115) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) ((bounds7 M))))))))

#axiomsClean correspondence
#axiomsClean bounded

end Attention

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceProjectedSource

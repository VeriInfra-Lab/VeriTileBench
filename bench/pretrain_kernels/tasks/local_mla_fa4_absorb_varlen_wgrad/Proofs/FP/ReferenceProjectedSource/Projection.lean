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

namespace Projection

private theorem binding0 : ProgramCorrespondence names (slice donor 195 16) (slice target 182 16) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 195 16) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 211 16) (slice target 198 16) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 211 16) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 227 16) (slice target 214 16) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 227 16) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 243 16) (slice target 230 16) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 243 16) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 259 16) (slice target 246 16) := by
  prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 259 16) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names (slice donor 275 16) (slice target 262 16) := by
  prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 275 16) := by
  prove_bound_transfer capacity

private theorem binding6 : ProgramCorrespondence names (slice donor 291 16) (slice target 278 16) := by
  prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 291 16) := by
  prove_bound_transfer capacity

private theorem binding7 : ProgramCorrespondence names (slice donor 307 2) (slice target 294 2) := by
  prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 307 2) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 195 16 ++ (slice donor 211 16 ++ (slice donor 227 16 ++ (slice donor 243 16 ++ (slice donor 259 16 ++ (slice donor 275 16 ++ (slice donor 291 16 ++ (slice donor 307 2))))))) = slice donor 195 114 := rfl

private theorem target_layout :
    slice target 182 16 ++ (slice target 198 16 ++ (slice target 214 16 ++ (slice target 230 16 ++ (slice target 246 16 ++ (slice target 262 16 ++ (slice target 278 16 ++ (slice target 294 2))))))) = slice target 182 114 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 195 114) (slice target 182 114) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (binding7)))))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 195 114) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) ((bounds7 M))))))))

#axiomsClean correspondence
#axiomsClean bounded

end Projection

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceProjectedSource

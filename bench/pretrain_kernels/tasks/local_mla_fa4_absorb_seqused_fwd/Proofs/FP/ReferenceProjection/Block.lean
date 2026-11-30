import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceProjection.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceProjection.Block

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceProjection

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 148 12) (slice targetBody 186 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 148 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 160 12) (slice targetBody 198 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 160 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 172 12) (slice targetBody 210 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 172 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 184 12) (slice targetBody 222 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 184 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 196 12) (slice targetBody 234 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 196 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 208 12) (slice targetBody 246 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 208 12) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 220 12) (slice targetBody 258 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 220 12) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 232 12) (slice targetBody 270 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 232 12) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 244 10) (slice targetBody 282 10) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 244 10) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 148 12 ++ (slice donorBody 160 12 ++ (slice donorBody 172 12 ++ (slice donorBody 184 12 ++ (slice donorBody 196 12 ++ (slice donorBody 208 12 ++ (slice donorBody 220 12 ++ (slice donorBody 232 12 ++ (slice donorBody 244 10)))))))) = slice donorBody 148 106 := rfl

private theorem targetBody_layout :
    slice targetBody 186 12 ++ (slice targetBody 198 12 ++ (slice targetBody 210 12 ++ (slice targetBody 222 12 ++ (slice targetBody 234 12 ++ (slice targetBody 246 12 ++ (slice targetBody 258 12 ++ (slice targetBody 270 12 ++ (slice targetBody 282 10)))))))) = slice targetBody 186 106 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 148 106) (slice targetBody 186 106) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 binding8))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 148 106) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (bounds8 M)))))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 148 106) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 186 106) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceProjection.Block

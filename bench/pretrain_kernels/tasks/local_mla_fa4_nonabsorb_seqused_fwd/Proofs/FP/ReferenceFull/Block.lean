import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.ReferenceFull.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.ReferenceFull.Block

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.ReferenceFull

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 0 12) (slice targetBody 0 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 0 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 12 12) (slice targetBody 12 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 12 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 24 12) (slice targetBody 24 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 24 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 36 12) (slice targetBody 36 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 36 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 48 12) (slice targetBody 48 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 48 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 60 12) (slice targetBody 60 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 60 12) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 72 12) (slice targetBody 72 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 72 12) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 84 12) (slice targetBody 84 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 84 12) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 96 12) (slice targetBody 96 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 96 12) := by
  prove_bound_transfer capacity

private theorem binding9 :
    ProgramCorrespondence names (slice donorBody 108 12) (slice targetBody 108 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 108 12) := by
  prove_bound_transfer capacity

private theorem binding10 :
    ProgramCorrespondence names (slice donorBody 120 12) (slice targetBody 120 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 120 12) := by
  prove_bound_transfer capacity

private theorem binding11 :
    ProgramCorrespondence names (slice donorBody 132 12) (slice targetBody 132 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 132 12) := by
  prove_bound_transfer capacity

private theorem binding12 :
    ProgramCorrespondence names (slice donorBody 144 12) (slice targetBody 144 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 144 12) := by
  prove_bound_transfer capacity

private theorem binding13 :
    ProgramCorrespondence names (slice donorBody 156 12) (slice targetBody 156 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 156 12) := by
  prove_bound_transfer capacity

private theorem binding14 :
    ProgramCorrespondence names (slice donorBody 168 12) (slice targetBody 168 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds14 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 168 12) := by
  prove_bound_transfer capacity

private theorem binding15 :
    ProgramCorrespondence names (slice donorBody 180 12) (slice targetBody 180 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds15 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 180 12) := by
  prove_bound_transfer capacity

private theorem binding16 :
    ProgramCorrespondence names (slice donorBody 192 12) (slice targetBody 192 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds16 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 192 12) := by
  prove_bound_transfer capacity

private theorem binding17 :
    ProgramCorrespondence names (slice donorBody 204 12) (slice targetBody 204 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds17 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 204 12) := by
  prove_bound_transfer capacity

private theorem binding18 :
    ProgramCorrespondence names (slice donorBody 216 12) (slice targetBody 216 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds18 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 216 12) := by
  prove_bound_transfer capacity

private theorem binding19 :
    ProgramCorrespondence names (slice donorBody 228 12) (slice targetBody 228 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds19 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 228 12) := by
  prove_bound_transfer capacity

private theorem binding20 :
    ProgramCorrespondence names (slice donorBody 240 12) (slice targetBody 240 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds20 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 240 12) := by
  prove_bound_transfer capacity

private theorem binding21 :
    ProgramCorrespondence names (slice donorBody 252 12) (slice targetBody 252 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds21 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 252 12) := by
  prove_bound_transfer capacity

private theorem binding22 :
    ProgramCorrespondence names (slice donorBody 264 12) (slice targetBody 264 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds22 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 264 12) := by
  prove_bound_transfer capacity

private theorem binding23 :
    ProgramCorrespondence names (slice donorBody 276 12) (slice targetBody 276 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds23 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 276 12) := by
  prove_bound_transfer capacity

private theorem binding24 :
    ProgramCorrespondence names (slice donorBody 288 12) (slice targetBody 288 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds24 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 288 12) := by
  prove_bound_transfer capacity

private theorem binding25 :
    ProgramCorrespondence names (slice donorBody 300 12) (slice targetBody 300 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds25 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 300 12) := by
  prove_bound_transfer capacity

private theorem binding26 :
    ProgramCorrespondence names (slice donorBody 312 12) (slice targetBody 312 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds26 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 312 12) := by
  prove_bound_transfer capacity

private theorem binding27 :
    ProgramCorrespondence names (slice donorBody 324 12) (slice targetBody 324 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds27 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 324 12) := by
  prove_bound_transfer capacity

private theorem binding28 :
    ProgramCorrespondence names (slice donorBody 336 12) (slice targetBody 336 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds28 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 336 12) := by
  prove_bound_transfer capacity

private theorem binding29 :
    ProgramCorrespondence names (slice donorBody 348 12) (slice targetBody 348 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds29 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 348 12) := by
  prove_bound_transfer capacity

private theorem binding30 :
    ProgramCorrespondence names (slice donorBody 360 12) (slice targetBody 360 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds30 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 360 12) := by
  prove_bound_transfer capacity

private theorem binding31 :
    ProgramCorrespondence names (slice donorBody 372 12) (slice targetBody 372 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds31 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 372 12) := by
  prove_bound_transfer capacity

private theorem binding32 :
    ProgramCorrespondence names (slice donorBody 384 12) (slice targetBody 384 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds32 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 384 12) := by
  prove_bound_transfer capacity

private theorem binding33 :
    ProgramCorrespondence names (slice donorBody 396 12) (slice targetBody 396 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds33 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 396 12) := by
  prove_bound_transfer capacity

private theorem binding34 :
    ProgramCorrespondence names (slice donorBody 408 12) (slice targetBody 408 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds34 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 408 12) := by
  prove_bound_transfer capacity

private theorem binding35 :
    ProgramCorrespondence names (slice donorBody 420 12) (slice targetBody 420 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds35 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 420 12) := by
  prove_bound_transfer capacity

private theorem binding36 :
    ProgramCorrespondence names (slice donorBody 432 4) (slice targetBody 432 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds36 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 432 4) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 0 12 ++ (slice donorBody 12 12 ++ (slice donorBody 24 12 ++ (slice donorBody 36 12 ++ (slice donorBody 48 12 ++ (slice donorBody 60 12 ++ (slice donorBody 72 12 ++ (slice donorBody 84 12 ++ (slice donorBody 96 12 ++ (slice donorBody 108 12 ++ (slice donorBody 120 12 ++ (slice donorBody 132 12 ++ (slice donorBody 144 12 ++ (slice donorBody 156 12 ++ (slice donorBody 168 12 ++ (slice donorBody 180 12 ++ (slice donorBody 192 12 ++ (slice donorBody 204 12 ++ (slice donorBody 216 12 ++ (slice donorBody 228 12 ++ (slice donorBody 240 12 ++ (slice donorBody 252 12 ++ (slice donorBody 264 12 ++ (slice donorBody 276 12 ++ (slice donorBody 288 12 ++ (slice donorBody 300 12 ++ (slice donorBody 312 12 ++ (slice donorBody 324 12 ++ (slice donorBody 336 12 ++ (slice donorBody 348 12 ++ (slice donorBody 360 12 ++ (slice donorBody 372 12 ++ (slice donorBody 384 12 ++ (slice donorBody 396 12 ++ (slice donorBody 408 12 ++ (slice donorBody 420 12 ++ (slice donorBody 432 4)))))))))))))))))))))))))))))))))))) = slice donorBody 0 436 := rfl

private theorem targetBody_layout :
    slice targetBody 0 12 ++ (slice targetBody 12 12 ++ (slice targetBody 24 12 ++ (slice targetBody 36 12 ++ (slice targetBody 48 12 ++ (slice targetBody 60 12 ++ (slice targetBody 72 12 ++ (slice targetBody 84 12 ++ (slice targetBody 96 12 ++ (slice targetBody 108 12 ++ (slice targetBody 120 12 ++ (slice targetBody 132 12 ++ (slice targetBody 144 12 ++ (slice targetBody 156 12 ++ (slice targetBody 168 12 ++ (slice targetBody 180 12 ++ (slice targetBody 192 12 ++ (slice targetBody 204 12 ++ (slice targetBody 216 12 ++ (slice targetBody 228 12 ++ (slice targetBody 240 12 ++ (slice targetBody 252 12 ++ (slice targetBody 264 12 ++ (slice targetBody 276 12 ++ (slice targetBody 288 12 ++ (slice targetBody 300 12 ++ (slice targetBody 312 12 ++ (slice targetBody 324 12 ++ (slice targetBody 336 12 ++ (slice targetBody 348 12 ++ (slice targetBody 360 12 ++ (slice targetBody 372 12 ++ (slice targetBody 384 12 ++ (slice targetBody 396 12 ++ (slice targetBody 408 12 ++ (slice targetBody 420 12 ++ (slice targetBody 432 4)))))))))))))))))))))))))))))))))))) = slice targetBody 0 436 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 0 436) (slice targetBody 0 436) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 (join binding13 (join binding14 (join binding15 (join binding16 (join binding17 (join binding18 (join binding19 (join binding20 (join binding21 (join binding22 (join binding23 (join binding24 (join binding25 (join binding26 (join binding27 (join binding28 (join binding29 (join binding30 (join binding31 (join binding32 (join binding33 (join binding34 (join binding35 binding36))))))))))))))))))))))))))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 0 436) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (append (bounds15 M) (append (bounds16 M) (append (bounds17 M) (append (bounds18 M) (append (bounds19 M) (append (bounds20 M) (append (bounds21 M) (append (bounds22 M) (append (bounds23 M) (append (bounds24 M) (append (bounds25 M) (append (bounds26 M) (append (bounds27 M) (append (bounds28 M) (append (bounds29 M) (append (bounds30 M) (append (bounds31 M) (append (bounds32 M) (append (bounds33 M) (append (bounds34 M) (append (bounds35 M) (bounds36 M)))))))))))))))))))))))))))))))))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 0 436) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 0 436) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.ReferenceFull.Block

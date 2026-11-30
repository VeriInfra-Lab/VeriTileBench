import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateMiddleSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.CandidateMiddleSource.Middle

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.CandidateMiddleSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 90 17) (slice targetBody 90 17) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 90 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 107 17) (slice targetBody 107 17) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 107 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 124 17) (slice targetBody 124 17) := by
  prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 124 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 141 17) (slice targetBody 141 17) := by
  prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 141 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 158 17) (slice targetBody 158 17) := by
  prove_reduction_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 158 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 175 17) (slice targetBody 175 17) := by
  prove_reduction_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 175 17) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 192 17) (slice targetBody 192 17) := by
  prove_reduction_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 192 17) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 209 17) (slice targetBody 209 17) := by
  prove_reduction_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 209 17) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 226 17) (slice targetBody 226 17) := by
  prove_reduction_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 226 17) := by
  prove_bound_transfer capacity

private theorem binding9 :
    ProgramCorrespondence names (slice donorBody 243 17) (slice targetBody 243 17) := by
  prove_reduction_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 243 17) := by
  prove_bound_transfer capacity

private theorem binding10 :
    ProgramCorrespondence names (slice donorBody 260 17) (slice targetBody 260 17) := by
  prove_reduction_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 260 17) := by
  prove_bound_transfer capacity

private theorem binding11 :
    ProgramCorrespondence names (slice donorBody 277 17) (slice targetBody 277 17) := by
  prove_reduction_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 277 17) := by
  prove_bound_transfer capacity

private theorem binding12 :
    ProgramCorrespondence names (slice donorBody 294 17) (slice targetBody 294 17) := by
  prove_reduction_correspondence

private theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 294 17) := by
  prove_bound_transfer capacity

private theorem binding13 :
    ProgramCorrespondence names (slice donorBody 311 9) (slice targetBody 311 9) := by
  prove_reduction_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 311 9) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 90 17 ++ (slice donorBody 107 17 ++ (slice donorBody 124 17 ++ (slice donorBody 141 17 ++ (slice donorBody 158 17 ++ (slice donorBody 175 17 ++ (slice donorBody 192 17 ++ (slice donorBody 209 17 ++ (slice donorBody 226 17 ++ (slice donorBody 243 17 ++ (slice donorBody 260 17 ++ (slice donorBody 277 17 ++ (slice donorBody 294 17 ++ (slice donorBody 311 9))))))))))))) = slice donorBody 90 230 := rfl

private theorem targetBody_layout :
    slice targetBody 90 17 ++ (slice targetBody 107 17 ++ (slice targetBody 124 17 ++ (slice targetBody 141 17 ++ (slice targetBody 158 17 ++ (slice targetBody 175 17 ++ (slice targetBody 192 17 ++ (slice targetBody 209 17 ++ (slice targetBody 226 17 ++ (slice targetBody 243 17 ++ (slice targetBody 260 17 ++ (slice targetBody 277 17 ++ (slice targetBody 294 17 ++ (slice targetBody 311 9))))))))))))) = slice targetBody 90 230 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 90 230) (slice targetBody 90 230) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 binding13)))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 90 230) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (bounds13 M))))))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 90 230) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 90 230) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.CandidateMiddleSource.Middle

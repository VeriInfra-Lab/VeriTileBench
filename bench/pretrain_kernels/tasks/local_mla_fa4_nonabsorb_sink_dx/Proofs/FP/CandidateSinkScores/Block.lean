import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkScores.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkScores.Block

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkScores

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 80 12) (slice targetBody 90 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 80 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 92 12) (slice targetBody 102 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 92 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 104 12) (slice targetBody 114 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 104 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 116 12) (slice targetBody 126 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 116 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 128 12) (slice targetBody 138 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 128 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 140 12) (slice targetBody 150 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 140 12) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 152 12) (slice targetBody 162 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 152 12) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 164 12) (slice targetBody 174 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 164 12) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 176 12) (slice targetBody 186 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 176 12) := by
  prove_bound_transfer capacity

private theorem binding9 :
    ProgramCorrespondence names (slice donorBody 188 12) (slice targetBody 198 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 188 12) := by
  prove_bound_transfer capacity

private theorem binding10 :
    ProgramCorrespondence names (slice donorBody 200 12) (slice targetBody 210 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 200 12) := by
  prove_bound_transfer capacity

private theorem binding11 :
    ProgramCorrespondence names (slice donorBody 212 12) (slice targetBody 222 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 212 12) := by
  prove_bound_transfer capacity

private theorem binding12 :
    ProgramCorrespondence names (slice donorBody 224 12) (slice targetBody 234 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 224 12) := by
  prove_bound_transfer capacity

private theorem binding13 :
    ProgramCorrespondence names (slice donorBody 236 12) (slice targetBody 246 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 236 12) := by
  prove_bound_transfer capacity

private theorem binding14 :
    ProgramCorrespondence names (slice donorBody 248 12) (slice targetBody 258 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds14 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 248 12) := by
  prove_bound_transfer capacity

private theorem binding15 :
    ProgramCorrespondence names (slice donorBody 260 12) (slice targetBody 270 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds15 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 260 12) := by
  prove_bound_transfer capacity

private theorem binding16 :
    ProgramCorrespondence names (slice donorBody 272 12) (slice targetBody 282 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds16 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 272 12) := by
  prove_bound_transfer capacity

private theorem binding17 :
    ProgramCorrespondence names (slice donorBody 284 12) (slice targetBody 294 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds17 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 284 12) := by
  prove_bound_transfer capacity

private theorem binding18 :
    ProgramCorrespondence names (slice donorBody 296 12) (slice targetBody 306 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds18 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 296 12) := by
  prove_bound_transfer capacity

private theorem binding19 :
    ProgramCorrespondence names (slice donorBody 308 2) (slice targetBody 318 2) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds19 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 308 2) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 80 12 ++ (slice donorBody 92 12 ++ (slice donorBody 104 12 ++ (slice donorBody 116 12 ++ (slice donorBody 128 12 ++ (slice donorBody 140 12 ++ (slice donorBody 152 12 ++ (slice donorBody 164 12 ++ (slice donorBody 176 12 ++ (slice donorBody 188 12 ++ (slice donorBody 200 12 ++ (slice donorBody 212 12 ++ (slice donorBody 224 12 ++ (slice donorBody 236 12 ++ (slice donorBody 248 12 ++ (slice donorBody 260 12 ++ (slice donorBody 272 12 ++ (slice donorBody 284 12 ++ (slice donorBody 296 12 ++ (slice donorBody 308 2))))))))))))))))))) = slice donorBody 80 230 := rfl

private theorem targetBody_layout :
    slice targetBody 90 12 ++ (slice targetBody 102 12 ++ (slice targetBody 114 12 ++ (slice targetBody 126 12 ++ (slice targetBody 138 12 ++ (slice targetBody 150 12 ++ (slice targetBody 162 12 ++ (slice targetBody 174 12 ++ (slice targetBody 186 12 ++ (slice targetBody 198 12 ++ (slice targetBody 210 12 ++ (slice targetBody 222 12 ++ (slice targetBody 234 12 ++ (slice targetBody 246 12 ++ (slice targetBody 258 12 ++ (slice targetBody 270 12 ++ (slice targetBody 282 12 ++ (slice targetBody 294 12 ++ (slice targetBody 306 12 ++ (slice targetBody 318 2))))))))))))))))))) = slice targetBody 90 230 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 80 230) (slice targetBody 90 230) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 (join binding13 (join binding14 (join binding15 (join binding16 (join binding17 (join binding18 binding19)))))))))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 80 230) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (append (bounds15 M) (append (bounds16 M) (append (bounds17 M) (append (bounds18 M) (bounds19 M))))))))))))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 80 230) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 90 230) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkScores.Block

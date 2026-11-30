import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part1

private theorem binding0 : ProgramCorrespondence names (slice donor 346 24) (slice target 337 24) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 346 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 370 24) (slice target 361 24) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 370 24) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 394 24) (slice target 385 24) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 394 24) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 418 24) (slice target 409 24) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 418 24) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 442 24) (slice target 433 24) := by
  prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 442 24) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names (slice donor 466 24) (slice target 457 24) := by
  prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 466 24) := by
  prove_bound_transfer capacity

private theorem binding6 : ProgramCorrespondence names (slice donor 490 24) (slice target 481 24) := by
  prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 490 24) := by
  prove_bound_transfer capacity

private theorem binding7 : ProgramCorrespondence names (slice donor 514 24) (slice target 505 24) := by
  prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 514 24) := by
  prove_bound_transfer capacity

private theorem binding8 : ProgramCorrespondence names (slice donor 538 9) (slice target 529 9) := by
  prove_position_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 538 9) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 346 24 ++ (slice donor 370 24 ++ (slice donor 394 24 ++ (slice donor 418 24 ++ (slice donor 442 24 ++ (slice donor 466 24 ++ (slice donor 490 24 ++ (slice donor 514 24 ++ (slice donor 538 9)))))))) = slice donor 346 201 := rfl

private theorem target_layout : slice target 337 24 ++ (slice target 361 24 ++ (slice target 385 24 ++ (slice target 409 24 ++ (slice target 433 24 ++ (slice target 457 24 ++ (slice target 481 24 ++ (slice target 505 24 ++ (slice target 529 9)))))))) = slice target 337 201 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 346 201) (slice target 337 201) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (binding8))))))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 346 201) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (bounds8 M))))))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 346 201) (relabel names.symm s) t) :
    Trace M limits (slice target 337 201) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part1
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateGradientSource

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateTailSource.Output

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateTailSource

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
attribute [local irreducible] Transfers

private theorem source0 :
    ProgramCorrespondence names (slice donorBody 674 5) (slice targetBody 644 5) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 674 5) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice donorBody 679 5) (slice targetBody 649 5) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 679 5) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (slice donorBody 684 4) (slice targetBody 654 4) := by
  prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 684 4) := by
  prove_bound_transfer capacity

private theorem source3 :
    ProgramCorrespondence names (slice donorBody 688 4) (slice targetBody 658 4) := by
  prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 688 4) := by
  prove_bound_transfer capacity

private theorem source4 :
    ProgramCorrespondence names (slice donorBody 692 5) (slice targetBody 662 5) := by
  prove_reduction_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 692 5) := by
  prove_bound_transfer capacity

private theorem source5 :
    ProgramCorrespondence names (slice donorBody 697 4) (slice targetBody 667 4) := by
  prove_reduction_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 697 4) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 674 5 ++ (slice donorBody 679 5 ++ (slice donorBody 684 4 ++ (slice donorBody 688 4 ++ (slice donorBody 692 5 ++ (slice donorBody 697 4))))) = slice donorBody 674 27 := rfl

private theorem new_layout :
    slice targetBody 644 5 ++ (slice targetBody 649 5 ++ (slice targetBody 654 4 ++ (slice targetBody 658 4 ++ (slice targetBody 662 5 ++ (slice targetBody 667 4))))) = slice targetBody 644 27 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 674 27) (slice targetBody 644 27) :=
  old_layout ▸ new_layout ▸ join source0 (join source1 (join source2 (join source3 (join source4 (source5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 674 27) :=
  old_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 674 27) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 644 27) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateTailSource.Output

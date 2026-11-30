import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateLateSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateLateSource.Tail

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateLateSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 811 17) (slice targetBody 945 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 811 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 828 17) (slice targetBody 962 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 828 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 845 17) (slice targetBody 979 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 845 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 862 17) (slice targetBody 996 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 862 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 879 17) (slice targetBody 1013 17) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 879 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 896 17) (slice targetBody 1030 17) := by
  prove_gradient_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 896 17) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 913 17) (slice targetBody 1047 17) := by
  prove_gradient_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 913 17) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 930 17) (slice targetBody 1064 17) := by
  prove_gradient_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 930 17) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 947 17) (slice targetBody 1081 17) := by
  prove_gradient_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 947 17) := by
  prove_bound_transfer capacity

private theorem binding9 :
    ProgramCorrespondence names (slice donorBody 964 17) (slice targetBody 1098 17) := by
  prove_gradient_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 964 17) := by
  prove_bound_transfer capacity

private theorem binding10 :
    ProgramCorrespondence names (slice donorBody 981 10) (slice targetBody 1115 10) := by
  prove_gradient_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 981 10) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 811 17 ++ (slice donorBody 828 17 ++ (slice donorBody 845 17 ++ (slice donorBody 862 17 ++ (slice donorBody 879 17 ++ (slice donorBody 896 17 ++ (slice donorBody 913 17 ++ (slice donorBody 930 17 ++ (slice donorBody 947 17 ++ (slice donorBody 964 17 ++ (slice donorBody 981 10)))))))))) = slice donorBody 811 180 := rfl

private theorem targetBody_layout :
    slice targetBody 945 17 ++ (slice targetBody 962 17 ++ (slice targetBody 979 17 ++ (slice targetBody 996 17 ++ (slice targetBody 1013 17 ++ (slice targetBody 1030 17 ++ (slice targetBody 1047 17 ++ (slice targetBody 1064 17 ++ (slice targetBody 1081 17 ++ (slice targetBody 1098 17 ++ (slice targetBody 1115 10)))))))))) = slice targetBody 945 180 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 811 180) (slice targetBody 945 180) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 binding10))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 811 180) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (bounds10 M)))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 811 180) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 945 180) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateLateSource.Tail

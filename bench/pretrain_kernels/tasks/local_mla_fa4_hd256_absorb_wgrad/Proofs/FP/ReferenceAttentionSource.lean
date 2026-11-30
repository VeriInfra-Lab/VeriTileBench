import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Heads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.QueryRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.KeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Scores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Transfers

private theorem adjacent (body : List ComputeStmt) (start width next : Nat) :
    slice body start width ++ slice body (start + width) next = slice body start (width + next) := by
  simpa only [slice, List.drop_drop] using
    (List.take_add (l := body.drop start) (i := width) (j := next)).symm

private theorem partition (body : List ComputeStmt) (start : Nat) :
    slice body start 57 ++ (slice body (start + 57) 49 ++ (slice body (start + 106) 8 ++ (slice body (start + 114) 35 ++ (slice body (start + 149) 35 ++ (slice body (start + 184) 24))))) = slice body start 208 := by
  have cut4 : slice body (start + 149) 35 ++ slice body (start + 184) 24 = slice body (start + 149) 59 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 149) 35 24
  have cut3 : slice body (start + 114) 35 ++ slice body (start + 149) 59 = slice body (start + 114) 94 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 114) 35 59
  have cut2 : slice body (start + 106) 8 ++ slice body (start + 114) 94 = slice body (start + 106) 102 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 106) 8 94
  have cut1 : slice body (start + 57) 49 ++ slice body (start + 106) 102 = slice body (start + 57) 151 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 57) 49 102
  have cut0 : slice body start 57 ++ slice body (start + 57) 151 = slice body start 208 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body start 57 151
  rw [cut4, cut3, cut2, cut1, cut0]

attribute [local irreducible] Kernels.original local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original in
private theorem binding :
    ProgramCorrespondence names (slice donorBody 99 208) (slice targetBody 89 208) := by
  rw [← partition donorBody 99, ← partition targetBody 89]
  exact join Query.correspondence (join Key.correspondence (join Heads.correspondence (join QueryRotation.correspondence (join KeyRotation.correspondence (Scores.correspondence)))))

attribute [local irreducible] Kernels.original local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original in
private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 99 208) := by
  rw [← partition donorBody 99]
  exact append (Query.bounded M) (append (Key.bounded M) (append (Heads.bounded M) (append (QueryRotation.bounded M) (append (KeyRotation.bounded M) (Scores.bounded M)))))

attribute [local irreducible] relabel Kernels.original local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original in
theorem transport_scores (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donorBody 99 208) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 89 208) s (relabel names t) :=
  transfer M _ _ s t binding (bounded M) ran

#axiomsClean transport_scores
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource

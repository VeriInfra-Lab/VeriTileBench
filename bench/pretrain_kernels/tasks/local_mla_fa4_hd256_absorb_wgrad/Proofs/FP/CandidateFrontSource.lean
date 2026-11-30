import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.QueryRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.KeyRotation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource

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
    slice body start 57 ++ (slice body (start + 57) 49 ++ (slice body (start + 106) 35 ++ (slice body (start + 141) 35))) = slice body start 176 := by
  have cut2 : slice body (start + 106) 35 ++ slice body (start + 141) 35 = slice body (start + 106) 70 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 106) 35 35
  have cut1 : slice body (start + 57) 49 ++ slice body (start + 106) 70 = slice body (start + 57) 119 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 57) 49 70
  have cut0 : slice body start 57 ++ slice body (start + 57) 119 = slice body start 176 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body start 57 119
  rw [cut2, cut1, cut0]

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
private theorem binding :
    ProgramCorrespondence names (slice donorBody 90 176) (slice targetBody 80 176) := by
  rw [← partition donorBody 90, ← partition targetBody 80]
  exact join Query.correspondence (join Key.correspondence (join QueryRotation.correspondence (KeyRotation.correspondence)))

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 90 176) := by
  rw [← partition donorBody 90]
  exact append (Query.bounded M) (append (Key.bounded M) (append (QueryRotation.bounded M) (KeyRotation.bounded M)))

attribute [local irreducible] relabel Kernels.candidate local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
theorem transport_rotary (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donorBody 90 176) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 80 176) s (relabel names t) :=
  transfer M _ _ s t binding (bounded M) ran

#axiomsClean transport_rotary
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource

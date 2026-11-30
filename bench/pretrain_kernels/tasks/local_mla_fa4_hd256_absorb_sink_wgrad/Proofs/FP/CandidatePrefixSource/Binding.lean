import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidatePrefixSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidatePrefixSource.Middle
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidatePrefixSource.Last

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 700000
attribute [local irreducible] Transfers

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem adjacent (body : List ComputeStmt) (start width next : Nat) :
    slice body start width ++ slice body (start + width) next = slice body start (width + next) := by
  simpa only [slice, List.drop_drop] using
    (List.take_add (l := body.drop start) (i := width) (j := next)).symm

theorem layout (body : List ComputeStmt) :
    slice body 0 20 ++ (slice body 20 20 ++
      (slice body 40 20 ++ slice body 60 25)) = body.take 85 := by
  have last : slice body 40 20 ++ slice body 60 25 = slice body 40 45 := adjacent body 40 20 25
  have middle : slice body 20 20 ++ slice body 40 45 = slice body 20 65 := adjacent body 20 20 45
  rw [last, middle]
  exact adjacent body 0 20 65

theorem prefix_target : target.take 85 ++ slice target 85 5 = target.take 90 :=
  (List.take_add (l := target) (i := 85) (j := 5)).symm

private theorem rewrite_binding {a a' b b' : List ComputeStmt}
    (corresponds : ProgramCorrespondence names a b) (old : a = a') (new : b = b') :
    ProgramCorrespondence names a' b' := by
  subst a'
  subst b'
  exact corresponds

attribute [local irreducible] Kernels.original Kernels.candidate in
theorem binding :
    ProgramCorrespondence names (reference.take 85) (target.take 85) :=
  rewrite_binding (join source0 (join source1 (join source2 source3))) (layout reference) (layout target)


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource

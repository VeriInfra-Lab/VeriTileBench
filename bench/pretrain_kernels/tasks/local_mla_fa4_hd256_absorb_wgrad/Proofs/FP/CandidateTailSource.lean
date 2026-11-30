import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.Gradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.FirstWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.FirstAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.SecondCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.SecondWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.SecondAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateTailSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateBackwardExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Transfers

private theorem adjacent (body : List ComputeStmt) (start width next : Nat) :
    slice body start width ++ slice body (start + width) next = slice body start (width + next) := by
  simpa only [slice, List.drop_drop] using
    (List.take_add (l := body.drop start) (i := width) (j := next)).symm

private theorem partition (body : List ComputeStmt) (start : Nat) :
    slice body start 25 ++ (slice body (start + 25) 36 ++ (slice body (start + 61) 48 ++ (slice body (start + 109) 25 ++ (slice body (start + 134) 36 ++ (slice body (start + 170) 48 ++ (slice body (start + 218) 27)))))) = slice body start 245 := by
  have cut5 : slice body (start + 170) 48 ++ slice body (start + 218) 27 = slice body (start + 170) 75 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 170) 48 27
  have cut4 : slice body (start + 134) 36 ++ slice body (start + 170) 75 = slice body (start + 134) 111 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 134) 36 75
  have cut3 : slice body (start + 109) 25 ++ slice body (start + 134) 111 = slice body (start + 109) 136 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 109) 25 111
  have cut2 : slice body (start + 61) 48 ++ slice body (start + 109) 136 = slice body (start + 61) 184 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 61) 48 136
  have cut1 : slice body (start + 25) 36 ++ slice body (start + 61) 184 = slice body (start + 25) 220 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body (start + 25) 36 184
  have cut0 : slice body start 25 ++ slice body (start + 25) 220 = slice body start 245 := by
    simpa only [Nat.add_assoc, Nat.add_zero] using adjacent body start 25 220
  rw [cut5, cut4, cut3, cut2, cut1, cut0]

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
private theorem binding :
    ProgramCorrespondence names (slice donorBody 456 245) (slice targetBody 426 245) := by
  rw [← partition donorBody 456, ← partition targetBody 426]
  exact join Gradient.correspondence (join FirstWeights.correspondence (join FirstAdjoints.correspondence (join SecondCast.correspondence (join SecondWeights.correspondence (join SecondAdjoints.correspondence (Output.correspondence))))))

attribute [local irreducible] Kernels.candidate local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 456 245) := by
  rw [← partition donorBody 456]
  exact append (Gradient.bounded M) (append (FirstWeights.bounded M) (append (FirstAdjoints.bounded M) (append (SecondCast.bounded M) (append (SecondWeights.bounded M) (append (SecondAdjoints.bounded M) (Output.bounded M))))))

private theorem donor_tail : slice donorBody 456 245 = donorBody.drop 456 := by
  exact List.take_of_length_le (show (donorBody.drop 456).length ≤ 245 by decide +kernel)

private theorem target_tail : slice targetBody 426 245 = targetBody.drop 426 := by
  exact List.take_of_length_le (show (targetBody.drop 426).length ≤ 245 by decide +kernel)

private theorem out_cell (s : State Word) : (relabel names s).mem "out" 0 = s.mem "out" 0 := rfl

attribute [local irreducible] relabel Kernels.candidate local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (incoming : local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardPass.Input (relabel names.symm s))
    (coefficients : local_mla_fa4_hd256_absorb_sink_wgrad.CandidateWeightTileWords.Coefficients (relabel names.symm s)) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 426) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, ran, result⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardExecution.execute rest (relabel names.symm s) incoming coefficients
  have tail := transfer (backend rest) _ _ s t binding (bounded (backend rest)) (pin ran donor_tail.symm)
  exact ⟨relabel names t, pin tail target_tail, (out_cell t).trans result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateTailSource

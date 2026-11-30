import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.FirstCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.FirstWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.FirstDelta
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.SecondCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.SecondWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.SecondDelta
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateBackwardPass

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateBackwardSoftmax

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_wgrad
open CandidateBackwardSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6100000
attribute [local irreducible] Transfers

def offset : Sequence → Nat
  | .first => 426
  | .second => 549

private def donorOffset : Sequence → Nat
  | .first => 456
  | .second => 565

private theorem layout (code : List ComputeStmt) (start : Nat) :
    slice code start 25 ++ (slice code (start + 25) 36 ++ slice code (start + 61) 25) = slice code start 86 := by
  unfold slice
  have second : (code.drop (start + 25)).take 36 ++ (code.drop (start + 61)).take 25 =
      (code.drop (start + 25)).take 61 := by
    simpa only [List.drop_drop, Nat.add_assoc, Nat.add_comm 36] using
      (List.take_add (l := code.drop (start + 25)) (i := 36) (j := 25)).symm
  rw [second]
  simpa only [List.drop_drop, Nat.add_comm 25] using
    (List.take_add (l := code.drop start) (i := 25) (j := 61)).symm

private theorem binding (seq : Sequence) :
    ProgramCorrespondence names (slice donorBody (donorOffset seq) 86) (slice targetBody (offset seq) 86) := by
  rw [← layout donorBody, ← layout targetBody]
  cases seq
  · exact join FirstCast.correspondence (join FirstWeights.correspondence FirstDelta.correspondence)
  · exact join SecondCast.correspondence (join SecondWeights.correspondence SecondDelta.correspondence)

private theorem bounded (M : Algebra Word) (seq : Sequence) :
    Transfers M former (sourceBounds names limits) (slice donorBody (donorOffset seq) 86) := by
  rw [← layout donorBody]
  cases seq
  · exact append (FirstCast.bounded M) (append (FirstWeights.bounded M) (FirstDelta.bounded M))
  · exact append (SecondCast.bounded M) (append (SecondWeights.bounded M) (SecondDelta.bounded M))

private theorem keeps_saved (seq : Sequence) :
    (slice donorBody (donorOffset seq) 25).all (avoids "candidate_vcat_10") = Bool.true := by
  cases seq <;> decide +kernel

structure Ready (seq : Sequence) (s : State Word) : Prop where
  delta : CandidateBackwardDelta.Delta seq s
  weights : CandidateBackwardWeights.Weights seq s
  casts : CandidateGradientCastPass.Output seq s

private theorem donor_input (s : State Word) (input : CandidateForward.Ready s) :
    CandidateBackwardPass.Input (relabel names.symm s) := by
  have query := source_memory (names := names) (source := "candidate_vcat_5") (by decide +kernel) input.query
  have key := source_memory (names := names) (source := "candidate_vcat_6") (by decide +kernel) input.key
  have value := source_memory (names := names) (source := "candidate_vbmm_5") (by decide +kernel) input.values
  have gradient := source_memory (names := names) (source := "candidate_vmm_8") (by decide +kernel) input.gradient
  have out := source_memory (names := names) (source := "candidate_vcat_9") (by decide +kernel) input.joined
  have lse := source_memory (names := names) (source := "candidate_vcat_10") (by decide +kernel) input.normalizers
  exact ⟨⟨query, key, value, gradient, out⟩, CandidateGradientNormalizeWords.normalizers _ lse⟩

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : CandidateForward.Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 86) s (relabel names t) ∧ Ready seq t := by
  let seed := relabel names.symm s
  have before := donor_input s input
  obtain ⟨a, cast, casts⟩ := CandidateGradientCastPass.execute rest seq seed before.cast
  have castRun : Trace (backend rest) former (slice donorBody (donorOffset seq) 25) seed a := by
    cases seq <;> exact cast
  have saved := CandidateBackwardWeights.carry castRun (keeps_saved seq) before.saved
  obtain ⟨b, weightsRun, weights, nextCasts⟩ := CandidateBackwardWeights.execute rest seq a casts saved
  obtain ⟨t, deltaRun, delta, probability, wide⟩ := CandidateBackwardDelta.execute rest seq b nextCasts weights
  have remaining : Trace (backend rest) former
      (slice donorBody (donorOffset seq + 25) 36 ++ slice donorBody (donorOffset seq + 61) 25) a t := by
    cases seq <;> exact weightsRun.concat deltaRun
  have numerical := pin (castRun.concat remaining) (layout donorBody (donorOffset seq))
  exact ⟨t, transfer (backend rest) _ _ s t (binding seq) (bounded (backend rest) seq) numerical,
    ⟨delta, probability, wide⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateBackwardSoftmax

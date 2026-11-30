import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateQueryAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.FirstProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardSource.SecondProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateBackwardPass

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateBackwardAfterCast

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_wgrad
open CandidateBackwardSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 7200000
attribute [local irreducible] Transfers

private abbrev oldDelta (seq : Sequence) := CandidateGradientDerivative.output seq .multiply
private abbrev oldKey (seq : Sequence) := CandidateGradientCastPass.port seq .key

private def productsAt : Sequence → Nat
  | .first => 526
  | .second => 649

private def donorAt : Sequence → Nat
  | .first => 542
  | .second => 651

private theorem products_source (seq : Sequence) :
    ProgramCorrespondence names (slice donorBody (donorAt seq) 23) (slice targetBody (productsAt seq) 23) := by
  cases seq
  · exact FirstProducts.correspondence
  · exact SecondProducts.correspondence

private theorem products_bounds (M : Algebra Word) (seq : Sequence) :
    Transfers M former (sourceBounds names limits) (slice donorBody (donorAt seq) 23) := by
  cases seq
  · exact FirstProducts.bounded M
  · exact SecondProducts.bounded M

private theorem query_keeps (seq : Sequence) :
    ([oldDelta seq, CandidateBackwardWeights.weightPort seq] ++ CandidateBackwardWeights.castPorts seq).all
      (fun r => (slice targetBody (CandidateQueryAdjoint.offset seq) 14).all (avoids (names.regions r))) = Bool.true := by
  cases seq <;> decide +kernel

private theorem query_port_frame {seq : Sequence} {r : RegionName}
    (used : r ∈ ([oldDelta seq, CandidateBackwardWeights.weightPort seq] ++ CandidateBackwardWeights.castPorts seq)) :
    (slice targetBody (CandidateQueryAdjoint.offset seq) 14).all (avoids (names.regions r)) = Bool.true :=
  List.all_eq_true.mp (query_keeps seq) r used

private theorem carry {M : Algebra Word} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace M limits body s t) (frame : body.all (avoids r) = Bool.true)
    (known : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i fit => (preserved M r i _ frame s t ran.ran).trans (known i fit)

private theorem carry_across_query {M : Algebra Word} {seq : Sequence} {s t : State Word}
    {r : RegionName} {size : Nat} {word : Nat → Cell Word}
    (ran : Trace M limits (slice targetBody (CandidateQueryAdjoint.offset seq) 14) (relabel names s) t)
    (used : r ∈ ([oldDelta seq, CandidateBackwardWeights.weightPort seq] ++ CandidateBackwardWeights.castPorts seq))
    (before : MemoryAs s r size word) : MemoryAs (relabel names.symm t) r size word :=
  source_memory (names := names) rfl
    (carry ran (query_port_frame used) (target_memory (names := names) rfl before))

private theorem after_query {M : Algebra Word} {seq : Sequence} {s t : State Word}
    (ran : Trace M limits (slice targetBody (CandidateQueryAdjoint.offset seq) 14) (relabel names s) t)
    (data : CandidateBackwardSoftmax.Ready seq s) : CandidateBackwardSoftmax.Ready seq (relabel names.symm t) := by
  refine ⟨carry_across_query ran (by simp) data.delta, carry_across_query ran (by simp) data.weights, ?_⟩
  exact ⟨carry_across_query ran (by simp [CandidateBackwardWeights.castPorts]) data.casts.query,
    carry_across_query ran (by simp [CandidateBackwardWeights.castPorts]) data.casts.key,
    carry_across_query ran (by simp [CandidateBackwardWeights.castPorts]) data.casts.value,
    carry_across_query ran (by simp [CandidateBackwardWeights.castPorts]) data.casts.gradient,
    carry_across_query ran (by simp [CandidateBackwardWeights.castPorts]) data.casts.output⟩

private def sourceOffset : Sequence → Nat
  | .first => 481
  | .second => 590

private def afterCasts : Sequence → Nat
  | .first => 451
  | .second => 574

private theorem softmax_source (seq : Sequence) :
    ProgramCorrespondence names (slice donorBody (sourceOffset seq) 61)
      (slice targetBody (afterCasts seq) 61) := by
  cases seq
  · exact join FirstWeights.correspondence FirstDelta.correspondence
  · exact join SecondWeights.correspondence SecondDelta.correspondence

private theorem softmax_bounds (M : Algebra Word) (seq : Sequence) :
    Transfers M former (sourceBounds names limits) (slice donorBody (sourceOffset seq) 61) := by
  cases seq
  · exact append (FirstWeights.bounded M) (FirstDelta.bounded M)
  · exact append (SecondWeights.bounded M) (SecondDelta.bounded M)

private theorem layout (seq : Sequence) :
    slice targetBody (afterCasts seq) 61 ++
      (slice targetBody (CandidateQueryAdjoint.offset seq) 14 ++ slice targetBody (productsAt seq) 23) =
    slice targetBody (afterCasts seq) 98 := by cases seq <;> rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
/-- Continue the actual backward pass after all five widening casts have supplied their words. -/
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateGradientCastPass.Output seq (relabel names.symm s))
    (saved : CandidateGradientNormalizeWords.LogNormalizers (relabel names.symm s)) :
    ∃ t, Trace (backend rest) limits (slice targetBody (afterCasts seq) 98) s t ∧
      CandidateBackwardPass.Ready seq t := by
  let M := backend rest
  obtain ⟨weightsState, weightsRun, weights, nextCasts⟩ :=
    CandidateBackwardWeights.execute rest seq (relabel names.symm s) casts saved
  obtain ⟨a, deltaRun, delta, probability, wide⟩ :=
    CandidateBackwardDelta.execute rest seq weightsState nextCasts weights
  have donorRun : Trace M former (slice donorBody (sourceOffset seq) 61) (relabel names.symm s) a := by
    cases seq <;> exact weightsRun.concat deltaRun
  have softmax := transfer M _ _ s a (softmax_source seq) (softmax_bounds M seq) donorRun
  have data : CandidateBackwardSoftmax.Ready seq a := ⟨delta, probability, wide⟩
  obtain ⟨b, queryRun, query⟩ := CandidateQueryAdjoint.execute rest seq (relabel names a)
    (target_memory (names := names) (source := oldDelta seq) (target := CandidateQueryAdjoint.deltaPort seq)
      (by cases seq <;> decide +kernel) data.delta)
    (target_memory (names := names) (source := oldKey seq) (target := CandidateQueryAdjoint.keyPort seq)
      (by cases seq <;> decide +kernel) data.casts.key)
  have ready := after_query queryRun data
  obtain ⟨t, numerical, keys, values⟩ := CandidateBackwardProducts.execute rest seq (relabel names.symm b)
    ready.delta ready.weights ready.casts
  have oldRun : Trace (backend rest) former (slice donorBody (donorAt seq) 23) (relabel names.symm b) t := by
    cases seq <;> exact numerical
  have ran := transfer (backend rest) _ _ b t (products_source seq) (products_bounds (backend rest) seq) oldRun
  exact ⟨relabel names t, pin (softmax.concat (queryRun.concat ran)) (layout seq),
    ⟨carry ran (by cases seq <;> decide +kernel) query,
      target_memory (names := names) (source := CandidateGradientNarrow.output seq .key)
        (target := CandidateBackwardPass.keyPort seq) (by cases seq <;> decide +kernel) keys,
      target_memory (names := names) (source := CandidateGradientNarrow.output seq .value)
        (target := CandidateBackwardPass.valuePort seq) (by cases seq <;> decide +kernel) values⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateBackwardAfterCast

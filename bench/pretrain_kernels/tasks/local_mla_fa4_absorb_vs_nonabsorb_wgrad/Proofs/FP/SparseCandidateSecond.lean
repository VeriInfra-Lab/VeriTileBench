import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.SecondCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.SecondScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.SecondKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateRecomputedScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateDeltas
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateSecond

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateSparseBackward (targetBody donorBody slice)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 19000000
attribute [local irreducible] relabel
  local_mla_fa4_absorb_dx.Kernels.candidate
  local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.candidate

private theorem slices (body : List ComputeStmt) (start first tail : Nat) :
    slice body start first ++ slice body (start + first) tail =
      slice body start (first + tail) := by
  simp only [slice, List.take_add, List.drop_drop]

private abbrev Backend := CandidateScores.backend

private abbrev Zeros (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => fp zero32)

private theorem later_grad (i : Nat) : SparseCandidateCasts.wideUpstream .second i = zero32 := by
  have off : SparseCandidateCasts.upstreamAddress .second i ≠ 1024 := by
    simp only [SparseCandidateCasts.upstreamAddress, CandidateGradientSecondCasts.address]
    omega
  simp only [SparseCandidateCasts.wideUpstream, SparseGradientProjection.projectedGradient, if_neg off]
  decide +kernel

private structure Casts (s : State Word) : Prop where
  query : SparseCandidateCasts.WideHeads s "candidate_vto_copy_45" Bool.true
  key : SparseCandidateCasts.WideHeads s "candidate_vto_copy_46" Bool.false
  values : Zeros s "candidate_vto_copy_47" 131072
  gradient : Zeros s "candidate_vto_copy_48" 131072
  output : Zeros s "candidate_vto_copy_49" 131072

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

private theorem casts (rest : Algebra Word) (s : State Word) (input : SparseCandidateAttention.Ready s) :
    ∃ t, Trace (Backend rest) BufferBounds.bounds (slice targetBody 535 25) s t ∧ Casts t := by
  let names := CandidateSparseBackward.SecondCasts.names
  let seed := relabel names.symm s
  have before : SparseCandidateCasts.Input seed :=
    ⟨source_memory (names := names) (by decide +kernel) input.query,
     source_memory (names := names) (by decide +kernel) input.key,
     source_memory (names := names) (by decide +kernel) input.values,
     source_memory (names := names) (by decide +kernel) input.upstream,
     source_memory (names := names) (by decide +kernel) input.joinedValues⟩
  obtain ⟨a, ran, out⟩ := SparseCandidateCasts.execute rest .second seed before
  have gradient : Zeros a "candidate_vto_copy_47" 131072 := by
    have read : MemoryAs a "candidate_vto_copy_47" 131072
        (fun i => fp (SparseCandidateCasts.wideUpstream .second i)) := out.gradient
    simpa only [later_grad] using read
  exact ⟨relabel names a, CandidateSparseBackward.SecondCasts.all (Backend rest) s a ran,
    ⟨target_memory (names := names) (by decide +kernel) out.query,
     target_memory (names := names) (by decide +kernel) out.key,
     target_memory (names := names) (by decide +kernel) out.value,
     target_memory (names := names) (by decide +kernel) gradient,
     target_memory (names := names) (by decide +kernel) out.output⟩⟩

private theorem deltas (rest : Algebra Word) (s : State Word) (input : Casts s)
    (saved : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (Backend rest) BufferBounds.bounds (slice targetBody 560 61) s t ∧
      Zeros t "candidate_vmul_30" 131072 ∧ CandidateDeltas.Rebuilt .second t := by
  let names := CandidateSparseBackward.SecondScores.names
  let seed := relabel names.symm s
  have before : CandidateGradientCastPass.Output .second seed :=
    ⟨source_memory (names := names) (by decide +kernel) input.query,
     source_memory (names := names) (by decide +kernel) input.key,
     source_memory (names := names) (by decide +kernel) input.values,
     source_memory (names := names) (by decide +kernel) input.gradient,
     source_memory (names := names) (by decide +kernel) input.output⟩
  obtain ⟨t, ran, delta, rebuilt, _⟩ := CandidateDeltas.execute rest .second seed before
    (source_memory (names := names) (by decide +kernel) saved)
  exact ⟨relabel names t, CandidateSparseBackward.SecondScores.all (Backend rest) s t ran,
    target_memory (names := names) (by decide +kernel) delta,
    target_memory (names := names) (by decide +kernel) rebuilt⟩

private theorem applyAdjoints (rest : Algebra Word) (s : State Word)
    (q : SparseCandidateCasts.WideHeads s "candidate_vto_copy_45" Bool.true)
    (dy : Zeros s "candidate_vto_copy_48" 131072)
    (delta : Zeros s "candidate_vmul_30" 131072) (p : CandidateDeltas.Rebuilt .second s) :
    ∃ t, Trace (Backend rest) BufferBounds.bounds (slice targetBody 621 23) s t ∧
      MemoryAs t "candidate_vto_copy_51" 196608 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vto_copy_52" 131072 (fun _ => bf plus16) := by
  let names := CandidateSparseBackward.SecondKeyValue.names
  let seed := relabel names.symm s
  let M := Backend rest
  obtain ⟨a, dot, dotted⟩ := CandidateInputAdjoint.KeyPass.execute rest .second seed
    (source_memory (names := names) (by decide +kernel) delta)
    (source_memory (names := names) (by decide +kernel) q)
  obtain ⟨b, scale, scaled⟩ := CandidateAdjointNarrow.execute rest .second .keyScale a dotted
  obtain ⟨c, narrow, k⟩ := CandidateAdjointNarrow.execute rest .second .key b scaled
  have throughKey := dot.concat (scale.concat narrow)
  have probability : CandidateDeltas.Rebuilt .second seed :=
    source_memory (names := names) (by decide +kernel) p
  have gradient : CandidateGradientCastPass.WideZeros seed .second .upstream :=
    source_memory (names := names) (by decide +kernel) dy
  open CandidateInputAdjoint in
  obtain ⟨d, vd, value⟩ := CandidateInputAdjoint.ValuePass.execute rest .second c
    (CandidateProjections.keep throughKey (by decide +kernel) probability)
    (CandidateProjections.keep throughKey (by decide +kernel) gradient)
  obtain ⟨t, vn, v⟩ := CandidateAdjointNarrow.execute rest .second .value d value
  have tail := vd.concat vn
  have layout : slice donorBody 649 4 ++ (slice donorBody 653 5 ++
      (slice donorBody 658 5 ++ (slice donorBody 663 4 ++ slice donorBody 667 5))) =
      slice donorBody 649 23 := by
    rw [slices donorBody 663 4 5, slices donorBody 658 5 9, slices donorBody 653 5 14, slices donorBody 649 4 19]
  have walked := pin (dot.concat (scale.concat (narrow.concat tail))) layout
  exact ⟨relabel names t, CandidateSparseBackward.SecondKeyValue.all M s t walked,
    target_memory (names := names) (by decide +kernel)
      (CandidateProjections.keep tail (by decide +kernel) k),
    target_memory (names := names) (by decide +kernel) v⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : SparseCandidateAttention.Ready s) :
    ∃ t, Trace (Backend rest) BufferBounds.bounds (slice targetBody 535 109) s t ∧
      MemoryAs t "candidate_vto_copy_51" 196608 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vto_copy_52" 131072 (fun _ => bf plus16) := by
  obtain ⟨a, castRun, castWords⟩ := casts rest s input
  have prob := CandidateGradientNormalizeWords.normalizers s input.normalizers
  obtain ⟨b, deltaRun, delta, p⟩ := deltas rest a castWords (retain castRun (by decide +kernel) prob)
  obtain ⟨t, gradRun, k, v⟩ := applyAdjoints rest b
    (retain deltaRun (by decide +kernel) castWords.query)
    (retain deltaRun (by decide +kernel) castWords.gradient) delta p
  have layout : slice targetBody 535 25 ++ (slice targetBody 560 61 ++ slice targetBody 621 23) =
      slice targetBody 535 109 := by
    rw [slices targetBody 560 61 23, slices targetBody 535 25 84]
  exact ⟨t, pin (castRun.concat (deltaRun.concat gradRun)) layout, k, v⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateSecond

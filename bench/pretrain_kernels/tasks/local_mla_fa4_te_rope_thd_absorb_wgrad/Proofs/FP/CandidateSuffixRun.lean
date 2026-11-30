import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSuffixRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_wgrad
open local_mla_fa4_absorb_varlen_dx.CandidateScorePack (ScoreWords)
private abbrev donor := local_mla_fa4_absorb_varlen_wgrad.Kernels.candidate.surfaceBody
private abbrev former := local_mla_fa4_absorb_varlen_wgrad.BufferBounds.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 23000000

private theorem numericLayout :
    slice donor 346 201 ++ (slice donor 547 10 ++ (slice donor 557 337 ++ slice donor 894 17)) =
      slice donor 346 565 := rfl

attribute [local irreducible] local_mla_fa4_absorb_varlen_wgrad.Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (q : ScoreWords s "candidate_vcat_7" Bool.true)
    (k : ScoreWords s "candidate_vcat_8" Bool.false)
    (v : MemoryAs s "candidate_vbmm_6" 131072 (fun _ => bf plus16))
    (u : MemoryAs s "candidate_vmm_10" 131072 (fun _ => bf plus16))
    (norm : CandidateForward.Coefficients s) :
    ∃ t, Trace (backend (withLog rest)) former (slice donor 346 565) s t ∧ t.mem "out" 0 = bf plus16 := by
  let m := withLog rest
  let M := backend m
  let n := CandidateForwardSource.names
  let seed := relabel n.symm s
  have q' := CandidateForward.move_score (p := n.symm) rfl q
  have k' := CandidateForward.move_score (p := n.symm) rfl k
  have v' := source_memory (names := n) (source := "candidate_vbmm_6") rfl v
  have u' := source_memory (names := n) (source := "candidate_vmm_10") rfl u
  obtain ⟨a, forward, values⟩ := CandidateSegmentForward.execute rest seed q' k' v'
  obtain ⟨b, joined, output, lse⟩ := CandidateForwardJoin.execute m a values
  have early := forward.concat joined
  have ready : CandidateBackwardReplay.Inputs b := ⟨
    ⟨CandidateSegmentForward.keep_packed early (by decide +kernel) q',
      CandidateSegmentForward.keep_packed early (by decide +kernel) k',
      keep early (by decide +kernel) v', keep early (by decide +kernel) u'⟩, output, lse⟩
  let b' := relabel n b
  have scoreRun := CandidateForwardSource.Part2.execute M s a forward
  have joinRun := CandidateForwardSource.Part3.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ joined)
  obtain ⟨c, back, keys, values, coeff⟩ := CandidateBackward.execute m b'
    (CandidateForward.move_inputs rfl rfl rfl rfl rfl rfl ready)
    (keep (scoreRun.concat joinRun) (by decide +kernel) norm)
  obtain ⟨t, finish, first⟩ := CandidateExecution.writeGradients m c keys values coeff
  exact ⟨t, pin (scoreRun.concat (joinRun.concat (back.concat finish))) numericLayout, first⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSuffixRun

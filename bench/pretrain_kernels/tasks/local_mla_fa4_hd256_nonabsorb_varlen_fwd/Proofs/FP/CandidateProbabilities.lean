import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateProbabilityTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.FirstProbabilitySource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest model scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstRow (FirstRow First weight16)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open FirstProbabilitySource (donor body slice)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 20000000

private abbrev targetLimits := FirstProbabilitySource.limits

private theorem scale_stage (M : Algebra Word) (s : State Word)
    (initial : First s "candidate_vbmm_2" (fp scoreWord)) :
    ∃ a, Trace (model M) targetLimits (slice body 352 5) s a ∧
      First a "candidate_vmul_21" (fp CandidateProbabilityWords.scaledScore) := by
  let a := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateScoreScale.evaluate M 18432 s).val
  have ran : Trace (model M) targetLimits (slice body 352 5) s a :=
    pin ⟨(local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateScoreScale.evaluate M 18432 s).property,
      local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateScoreScale.safe M 18432 s targetLimits
        (by decide +kernel) (by decide) (by decide +kernel)⟩ local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateScoreScale.source
  have scaled := local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateFirstRow.scale M s 18432 (by decide) initial
  exact ⟨a, ran, scaled⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (initial : First s "candidate_vbmm_2" (fp scoreWord)) :
    ∃ t, Trace (model (witnessRest rest)) targetLimits (slice body 352 38) s t ∧
      FirstRow t "candidate_vto_copy_24" 8 (fun j => bf (weight16 j)) := by
  let M := witnessRest rest
  let names := FirstProbabilitySource.names
  obtain ⟨a, ran, scaled⟩ := scale_stage M s initial
  have input : First (relabel names.symm a) "candidate_vmul_23" (fp CandidateProbabilityWords.scaledScore) := by
    intro g
    have observed := relabel_mem names.symm a "candidate_vmul_21" (g.val * 2304)
    rw [show names.symm.regions "candidate_vmul_21" = "candidate_vmul_23" by decide +kernel] at observed
    exact observed.trans (scaled g)
  obtain ⟨t, tail, weights⟩ := CandidateProbabilityTail.execute rest (relabel names.symm a) input
  have transported := FirstProbabilitySource.transport (model M) a t tail
  have layout : slice body 352 5 ++ slice body 357 33 = slice body 352 38 := rfl
  refine ⟨relabel names t, pin (ran.concat transported) layout, ?_⟩
  intro g j
  have read := relabel_mem names t "candidate_vto_copy_32" (g.val * 2304 + j.val)
  rw [show names.regions "candidate_vto_copy_32" = "candidate_vto_copy_24" by decide +kernel] at read
  exact read.trans (weights g j)

#axiomsClean scale_stage
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateProbabilities

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePacked
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateRotationTrace
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidatePreparedSource
noncomputable section
set_option maxRecDepth 34000
theorem execute (rest : Algebra Word) (s : State Word) (input : local_mla_fa4_te_rope_absorb_fwd.CandidateProjected.Result s) :
    ∃ t, Trace (CandidateHeadInputs.model rest) limits (slice targetBody 186 115) s t ∧ CandidateHeadInputs.Result t := by
  obtain ⟨t, work, state⟩ := CandidateHeadInputs.rotate rest s input
  have identity (x : State Word) : relabel names x = x := by cases x <;> rfl
  have before : relabel names.symm s = s := by cases s <;> rfl
  have layout : slice donorBody 186 25 ++ (slice donorBody 211 45 ++ slice donorBody 256 45) = slice donorBody 186 115 := rfl
  let M := CandidateHeadInputs.model rest
  have actual := transfer M _ _ s t (join Angles.correspondence (join Query.correspondence Key.correspondence))
    (FP.AbsorbCandidateBounds.append (Angles.bounded M) (FP.AbsorbCandidateBounds.append (Query.bounded M) (Key.bounded M)))
    (before.symm ▸ pin work layout.symm)
  exact ⟨t, identity t ▸ pin actual (by rfl), state⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateRotationTrace

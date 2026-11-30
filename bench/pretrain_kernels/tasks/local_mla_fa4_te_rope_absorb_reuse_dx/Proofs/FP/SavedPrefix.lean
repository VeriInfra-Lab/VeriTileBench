import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SavedPrefixSource.Weights
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SavedPrefixSource.Project
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SavedPrefixSource.RotateQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SavedPrefixSource.RotateKey
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.SavedPrefix
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients (FiniteCoefficients)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model rotaryOperand)
open SavedPrefixSource (names limits slice targetBody donorBody)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (model rest) limits (targetBody.take 301) s t ∧ local_mla_fa4_te_rope_absorb_dx.CandidateHeadInputs.Result t ∧
      local_mla_fa4_te_rope_absorb_dx.SavedInputWords.Saved t ∧ FiniteCoefficients t := by
  let cfg := local_mla_fa4_te_rope_nonabsorb_wgrad.Models.candidateSeed (rotaryOperand rest)
  obtain ⟨t, old, fields⟩ := local_mla_fa4_te_rope_absorb_dx.CandidatePacked.prefixRun cfg s inputs
  have checked : Trace (model rest) local_mla_fa4_te_rope_absorb_dx.WitnessInput.bounds (donorBody.take 301) s t := old
  have angles := local_mla_fa4_te_rope_absorb_dx.AngleEvidence.read (rotaryOperand rest) s t checked
  have cut : donorBody.take 186 ++ slice donorBody 186 115 = donorBody.take 301 := rfl
  obtain ⟨u, raw, tail⟩ := split (pin checked cut.symm)
  have saved := local_mla_fa4_te_rope_absorb_dx.SavedInputWords.read rest s u inputs raw
  have layout : slice donorBody 0 80 ++ (slice donorBody 80 106 ++ (slice donorBody 186 70 ++ slice donorBody 256 45)) = donorBody.take 301 := rfl
  have left : relabel names.symm s = s := by cases s <;> rfl
  have right : relabel names t = t := by cases t <;> rfl
  open SavedPrefixSource in
    have run := transfer (model rest) _ _ s t (join Weights.correspondence (join Project.correspondence (join RotateQuery.correspondence RotateKey.correspondence)))
      (FP.AbsorbCandidateBounds.append (Weights.bounded _) (FP.AbsorbCandidateBounds.append (Project.bounded _)
        (FP.AbsorbCandidateBounds.append (RotateQuery.bounded _) (RotateKey.bounded _)))) (left.symm ▸ pin checked layout.symm)
    exact ⟨t, right ▸ pin run (by rfl), fields,
      ⟨keep tail (by decide +kernel) saved.queryInput,
        keep tail (by decide +kernel) saved.queryNorm,
        keep tail (by decide +kernel) saved.keyInput,
        keep tail (by decide +kernel) saved.keyNorm,
        keep tail (by decide +kernel) saved.queryGain,
        keep tail (by decide +kernel) saved.keyGain,
        keep tail (by decide +kernel) saved.queryWeight,
        keep tail (by decide +kernel) saved.queryHeads,
        keep tail (by decide +kernel) saved.keyWeight⟩, angles⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.SavedPrefix

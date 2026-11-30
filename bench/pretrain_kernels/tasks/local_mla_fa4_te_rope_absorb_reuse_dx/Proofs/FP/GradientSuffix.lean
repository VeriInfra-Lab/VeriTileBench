import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.AdjointPhase
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.PackedAdjointSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.PackedAdjointSource.Rotate
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.PackedAdjointSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.PackedAdjointSource.Query
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.GradientSuffix
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients (FiniteCoefficients)
open local_mla_fa4_te_rope_nonabsorb_dx.CandidateRotationRun (keep_coefficients)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model)
open PackedAdjointSource (names limits donorBody targetBody slice)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 22000000

theorem execute (rest : Algebra Word) (s : State Word)
    (left : local_mla_fa4_te_rope_absorb_dx.BackwardHeads.Half .first s) (right : local_mla_fa4_te_rope_absorb_dx.BackwardHeads.Half .second s)
    (coeff : local_mla_fa4_te_rope_absorb_dx.BackwardHeads.Coeff s) (saved : local_mla_fa4_te_rope_absorb_dx.SavedInputWords.Saved s) (angles : FiniteCoefficients s) :
    ∃ t, Trace (model rest) limits (slice targetBody 779 289) (relabel names s) t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, joined, heads⟩ := local_mla_fa4_te_rope_absorb_dx.BackwardHeads.finish rest s left right coeff
  have atHeads := keep_coefficients joined angles (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, rotation, k, q⟩ := local_mla_fa4_te_rope_absorb_dx.GradientRotation.execute rest a heads atHeads
  have before := joined.concat rotation
  have savedB : local_mla_fa4_te_rope_absorb_dx.SavedInputWords.Saved b :=
    ⟨keep before (by decide +kernel) saved.queryInput,
      keep before (by decide +kernel) saved.queryNorm,
      keep before (by decide +kernel) saved.keyInput,
      keep before (by decide +kernel) saved.keyNorm,
      keep before (by decide +kernel) saved.queryGain,
      keep before (by decide +kernel) saved.keyGain,
      keep before (by decide +kernel) saved.queryWeight,
      keep before (by decide +kernel) saved.queryHeads,
      keep before (by decide +kernel) saved.keyWeight⟩
  obtain ⟨t, finish, val⟩ := local_mla_fa4_te_rope_absorb_dx.InputGradient.execute rest b savedB (keep rotation (by decide +kernel) heads.latent) k q
  have cut : slice donorBody 826 84 ++ slice donorBody 910 96 = slice donorBody 826 180 := rfl
  have old := joined.concat (rotation.concat (pin finish cut.symm))
  have undo : relabel names.symm (relabel names s) = s := by
    have twice : names.symm.symm = names := by simp only [Renaming.symm, Equiv.symm_symm]
    have cancel := relabel_inverse names.symm s
    rwa [twice] at cancel
  open PackedAdjointSource in
    have actual := transfer (model rest) _ _ (relabel names s) t (join Join.correspondence (join Rotate.correspondence (join Key.correspondence Query.correspondence)))
      (FP.AbsorbCandidateBounds.append (Join.bounded _) (FP.AbsorbCandidateBounds.append (Rotate.bounded _)
        (FP.AbsorbCandidateBounds.append (Key.bounded _) (Query.bounded _)))) (undo.symm ▸ old)
    exact ⟨_, pin actual (by rfl), (relabel_mem names t "out" 0).trans val⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.GradientSuffix

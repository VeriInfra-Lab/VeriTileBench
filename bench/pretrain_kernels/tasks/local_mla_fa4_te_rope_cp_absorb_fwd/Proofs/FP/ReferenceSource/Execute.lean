import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part8
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part9
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part10
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Part11
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.Witness

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16 model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth keyWidth model_key_width)
open local_mla_fa4_te_rope_thd_absorb_fwd

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000

private theorem donor_layout : slice donor 0 40 ++ (slice donor 40 40 ++ (slice donor 80 40 ++ (slice donor 120 40 ++ (slice donor 160 40 ++ (slice donor 200 40 ++ (slice donor 240 40 ++ (slice donor 280 40 ++ (slice donor 320 40 ++ (slice donor 360 40 ++ (slice donor 400 40)))))))))) = donor := rfl
private theorem target_layout : slice target 0 40 ++ (slice target 40 40 ++ (slice target 80 40 ++ (slice target 120 40 ++ (slice target 160 40 ++ (slice target 200 40 ++ (slice target 240 40 ++ (slice target 280 40 ++ (slice target 320 40 ++ (slice target 360 40 ++ (slice target 400 40)))))))))) = target := rfl

private theorem source : ProgramCorrespondence names donor target :=
  donor_layout ▸ target_layout ▸ join (Part1.corresponds) (join (Part2.corresponds) (join (Part3.corresponds) (join (Part4.corresponds) (join (Part5.corresponds) (join (Part6.corresponds) (join (Part7.corresponds) (join (Part8.corresponds) (join (Part9.corresponds) (join (Part10.corresponds) (Part11.corresponds))))))))))

private theorem bounds (reuse : Bool) (M : Algebra Word) : Transfers M former (sourceBounds names (limits reuse)) donor :=
  donor_layout ▸ append (Part1.bounded reuse M) (append (Part2.bounded reuse M) (append (Part3.bounded reuse M) (append (Part4.bounded reuse M) (append (Part5.bounded reuse M) (append (Part6.bounded reuse M) (append (Part7.bounded reuse M) (append (Part8.bounded reuse M) (append (Part9.bounded reuse M) (append (Part10.bounded reuse M) (Part11.bounded reuse M))))))))))

abbrev machine (rest : Algebra Word) := local_mla_fa4_te_rope_thd_absorb_fwd.FPWitness.arithmetic rest

theorem literal_width (rest : Algebra Word) :
    (machine rest).literal (some .fp32) .real 512.0 = store32 keyWidth := by
  have commute : TrigonometricProfile.withSincos (withKeyWidth rest) =
      withKeyWidth (TrigonometricProfile.withSincos rest) := rfl
  change (model (witnessRest (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile
    (TrigonometricProfile.withSincos (withKeyWidth rest))))).literal (some .fp32) .real 512.0 = _
  rw [commute, ← VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.width_profile (TrigonometricProfile.withSincos rest)]
  exact model_key_width _ _

private theorem donor_source : SourceLayout.referenceBody Bool.true = donor := rfl

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (input : Inputs (relabel names.symm s)) :
    ∃ t, Trace (machine rest) (limits reuse) (if reuse then targetReuse else target) s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨t, ran, observed⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceExecution.execute
    (withKeyWidth rest) Bool.true (relabel names.symm s) (literal_width rest) input
  have old : Trace (machine rest) former donor (relabel names.symm s) t := donor_source ▸ ran
  have now := source.transfer_trace (machine rest) (limits reuse) s t old.ran
    (trace _ _ _ _ (bounds reuse (machine rest)) _ old.safe)
  have both : (if reuse then targetReuse else target) = target := by cases reuse <;> simp [same_reference]
  have out : names.symm.regions "out" = "out" := by decide +kernel
  exact ⟨relabel names t, both.symm ▸ now, (out ▸ relabel_mem names t "out" 0).trans observed⟩

#axiomsClean source
#axiomsClean bounds
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part8
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part9
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part10
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Part11
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16 model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth keyWidth model_key_width)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice names)
open local_mla_fa4_te_rope_thd_absorb_fwd

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000

private theorem donor_layout : slice donor 0 40 ++ (slice donor 40 40 ++ (slice donor 80 40 ++ (slice donor 120 40 ++ (slice donor 160 40 ++ (slice donor 200 40 ++ (slice donor 240 40 ++ (slice donor 280 40 ++ (slice donor 320 40 ++ (slice donor 360 40 ++ (slice donor 400 40)))))))))) = donor := rfl
private theorem target_layout : slice target 0 40 ++ (slice target 40 40 ++ (slice target 80 40 ++ (slice target 120 40 ++ (slice target 160 40 ++ (slice target 200 40 ++ (slice target 240 40 ++ (slice target 280 40 ++ (slice target 320 40 ++ (slice target 360 40 ++ (slice target 400 40)))))))))) = target := rfl

private theorem source : ProgramCorrespondence names donor target :=
  donor_layout ▸ target_layout ▸ join (Part1.corresponds) (join (Part2.corresponds) (join (Part3.corresponds) (join (Part4.corresponds) (join (Part5.corresponds) (join (Part6.corresponds) (join (Part7.corresponds) (join (Part8.corresponds) (join (Part9.corresponds) (join (Part10.corresponds) (Part11.corresponds))))))))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) donor :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (append (Part6.bounded M) (append (Part7.bounded M) (append (Part8.bounded M) (append (Part9.bounded M) (append (Part10.bounded M) (Part11.bounded M))))))))))

abbrev machine (rest : Algebra Word) := TrigonometricProfile.backend rest

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs (relabel names.symm s)) :
    ∃ t, Trace (machine rest) limits target s t ∧ t.mem "out" 0 = bf nan16 := by
  obtain ⟨t, old, observed⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceExecution.execute rest Bool.true (relabel names.symm s) input
  have now := source.transfer_trace (machine rest) limits s t old.ran
    (trace _ _ _ _ (bounds (machine rest)) _ old.safe)
  have out : names.symm.regions "out" = "out" := by decide +kernel
  exact ⟨relabel names t, now, (out ▸ relabel_mem names t "out" 0).trans observed⟩

#axiomsClean source
#axiomsClean bounds
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource

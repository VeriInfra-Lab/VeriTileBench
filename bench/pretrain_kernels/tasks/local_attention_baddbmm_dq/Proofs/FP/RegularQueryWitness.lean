import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.Binding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.RegularQueryWitnessIO
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.OldQueryExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.NewQueryExecution

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dq
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 zero16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

theorem runs (rest : Algebra Carrier) :
    ∃ left right,
      ScheduleSafe ((regularDerivativeBounds Bool.false))
        [{kernel:=Kernels.original,backend:=profile Bool.false rest,pids:=fun _=>0}] (uniformGradState RegularUniform.seed.val) ∧
      ScheduleSafe ((regularDerivativeBounds Bool.false))
        [{kernel:=Kernels.candidate,backend:=profile Bool.false rest,pids:=fun _=>0}] (uniformGradState RegularUniform.seed.val) ∧
      runSchedule [{kernel:=Kernels.original,backend:=profile Bool.false rest,pids:=fun _=>0}]
        (uniformGradState RegularUniform.seed.val)=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=profile Bool.false rest,pids:=fun _=>0}]
        (uniformGradState RegularUniform.seed.val)=some right ∧
      left.mem "out" 2816=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord)) ∧
      right.mem "out" 2816=Cell.mk .bf16 (value16 zero16) := by
  obtain ⟨left,leftProof,leftWord⟩ := oldQuery_execution rest
  obtain ⟨right,rightProof,rightWord⟩ := newQuery_execution rest
  let M := profile Bool.false rest
  have l := bind_source_trace Kernels.original M ((regularDerivativeBounds Bool.false)) (uniformGradState RegularUniform.seed.val) left
    oldQueryProgram originalQuery_source (by rfl) leftProof
  have r := bind_source_trace Kernels.candidate M ((regularDerivativeBounds Bool.false)) (uniformGradState RegularUniform.seed.val) right
    newQueryProgram candidateQuery_source (by rfl) rightProof
  exact ⟨left,right,l.1,r.1,l.2,r.2,leftWord,rightWord⟩

#axiomsClean runs
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dq

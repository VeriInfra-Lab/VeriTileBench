import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.Binding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularKeyWitnessIO
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldKeyExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewKeyExecution

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dk
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 zero16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

theorem runs (rest : Algebra Carrier) :
    ∃ left right,
      ScheduleSafe ((regularDerivativeBounds Bool.true))
        [{kernel:=Kernels.original,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}] (uniformGradState RegularUniform.seed.val) ∧
      ScheduleSafe ((regularDerivativeBounds Bool.true))
        [{kernel:=Kernels.candidate,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}] (uniformGradState RegularUniform.seed.val) ∧
      runSchedule [{kernel:=Kernels.original,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}]
        (uniformGradState RegularUniform.seed.val)=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}]
        (uniformGradState RegularUniform.seed.val)=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 zero16) := by
  obtain ⟨left,leftProof,leftWord⟩ := oldKey_execution rest
  obtain ⟨right,rightProof,rightWord⟩ := newKey_execution rest
  let M := profile Bool.false (valueRest rest)
  have l := bind_source_trace Kernels.original M ((regularDerivativeBounds Bool.true)) (uniformGradState RegularUniform.seed.val) left
    oldKeyProgram originalKey_source (by rfl) leftProof
  have r := bind_source_trace Kernels.candidate M ((regularDerivativeBounds Bool.true)) (uniformGradState RegularUniform.seed.val) right
    newKeyProgram candidateKey_source (by rfl) rightProof
  exact ⟨left,right,l.1,r.1,l.2,r.2,leftWord,rightWord⟩

#axiomsClean runs
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dk

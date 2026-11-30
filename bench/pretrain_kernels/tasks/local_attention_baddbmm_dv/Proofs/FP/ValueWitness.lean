import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.ValueWitnessIO
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.ValueBinding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldValueExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.NewValueExecution

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dv
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

theorem runs (rest : Algebra Carrier) :
    ∃ left right,
      ScheduleSafe (valueBounds Bool.false)
        [{kernel:=Kernels.original,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}] witnessState ∧
      ScheduleSafe (valueBounds Bool.false)
        [{kernel:=Kernels.candidate,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}] witnessState ∧
      runSchedule [{kernel:=Kernels.original,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}]
        witnessState=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=profile Bool.false (valueRest rest),pids:=fun _=>0}]
        witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  obtain ⟨left,leftProof,leftWord⟩ := oldValue_execution rest witnessState witness_inputs
  obtain ⟨right,rightProof,rightWord⟩ := newValue_execution rest witnessState witness_inputs
  let M := profile Bool.false (valueRest rest)
  have leftRun := bind_source_trace Kernels.original M (valueBounds Bool.false) witnessState left
    oldValueProgram originalValue_source (witness_initialized Kernels.original M) leftProof
  have rightRun := bind_source_trace Kernels.candidate M (valueBounds Bool.false) witnessState right
    newValueProgram candidateValue_source (witness_initialized Kernels.candidate M) rightProof
  exact ⟨left,right,leftRun.1,rightRun.1,leftRun.2,rightRun.2,leftWord,rightWord⟩

#axiomsClean runs
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dv

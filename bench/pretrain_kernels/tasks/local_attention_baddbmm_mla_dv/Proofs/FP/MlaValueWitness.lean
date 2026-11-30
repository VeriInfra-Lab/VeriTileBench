import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.MlaValueWitnessIO
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.MlaValueBinding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaValueExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaValueExecution

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dv
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

theorem runs (rest : Algebra Carrier) :
    ∃ left right,
      ScheduleSafe (valueBounds Bool.true)
        [{kernel:=Kernels.original,backend:=profile Bool.true rest,pids:=fun _=>0}] witnessState ∧
      ScheduleSafe (valueBounds Bool.true)
        [{kernel:=Kernels.candidate,backend:=profile Bool.true rest,pids:=fun _=>0}] witnessState ∧
      runSchedule [{kernel:=Kernels.original,backend:=profile Bool.true rest,pids:=fun _=>0}]
        witnessState=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=profile Bool.true rest,pids:=fun _=>0}]
        witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  obtain ⟨left,leftProof,leftWord⟩ := oldMlaValue_execution rest witnessState witness_inputs
  obtain ⟨right,rightProof,rightWord⟩ := newMlaValue_execution rest witnessState witness_inputs
  let M := profile Bool.true rest
  have l := bind_source_trace Kernels.original M (valueBounds Bool.true) witnessState left
    oldMlaValueProgram originalMlaValue_source (witness_initialized Kernels.original M) leftProof
  have r := bind_source_trace Kernels.candidate M (valueBounds Bool.true) witnessState right
    newMlaValueProgram candidateMlaValue_source (witness_initialized Kernels.candidate M) rightProof
  exact ⟨left,right,l.1,r.1,l.2,r.2,leftWord,rightWord⟩

#axiomsClean runs
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dv

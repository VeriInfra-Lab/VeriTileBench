import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.MlaQueryWitnessIO
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.MlaQuerySource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQueryExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQueryExecution

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dq
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 zero16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

theorem runs (rest : Algebra Carrier) :
    ∃ left right,
      ScheduleSafe (keyBounds)
        [{kernel:=Kernels.original,backend:=profile Bool.true rest,pids:=fun _=>0}] queryWitnessState ∧
      ScheduleSafe (keyBounds)
        [{kernel:=Kernels.candidate,backend:=profile Bool.true rest,pids:=fun _=>0}] queryWitnessState ∧
      runSchedule [{kernel:=Kernels.original,backend:=profile Bool.true rest,pids:=fun _=>0}]
        queryWitnessState=some left ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=profile Bool.true rest,pids:=fun _=>0}]
        queryWitnessState=some right ∧
      left.mem "out" 960=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue QueryGradient.oldDotWord)) ∧
      right.mem "out" 960=Cell.mk .bf16 (value16 zero16) := by
  obtain ⟨left,leftProof,leftWord⟩ := oldMlaQuery_execution rest
  obtain ⟨right,rightProof,rightWord⟩ := newMlaQuery_execution rest
  let M := profile Bool.true rest
  have l := bind_source_trace Kernels.original M (keyBounds) queryWitnessState left
    oldMlaQueryProgram originalMlaQuery_source (by rfl) leftProof
  have r := bind_source_trace Kernels.candidate M (keyBounds) queryWitnessState right
    newMlaQueryProgram candidateMlaQuery_source (by rfl) rightProof
  exact ⟨left,right,l.1,r.1,l.2,r.2,leftWord,rightWord⟩

#axiomsClean runs
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dq

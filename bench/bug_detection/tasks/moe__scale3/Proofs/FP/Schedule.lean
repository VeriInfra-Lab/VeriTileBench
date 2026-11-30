import bench.bug_detection.tasks.moe__s16.Proofs.FP.Execution
import bench.bug_detection.tasks.moe__scale3.Proofs.FP.SourceBinding
import bench.bug_detection.tasks.moe__scale3.Proofs.FP.Witness
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
namespace VeriTile.Bench.BugDetection.moe__scale3.FPWitness
open VeriTile Triton FP.Structural FP.MoEPacked FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
open VeriTile.Triton.FP.MoETopKRenorm (profile)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 11000000
attribute [local irreducible] ComputeKernel.surfaceBody

theorem original_runs (rest : Algebra Carrier) :
    ∃ left, ScheduleSafe capacityBounds [{kernel:=Kernels.original,backend:=profile rest,pids:=fun _=>0}] witnessInitial ∧
      runSchedule [{kernel:=Kernels.original,backend:=profile rest,pids:=fun _=>0}] witnessInitial=some left ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 originalResult) := by
  obtain ⟨left,ran,value⟩ := full_trace rest Bool.false 16 (by decide) capacityBounds fit witnessInitial witness_sparse
  have h := bind_source_trace Kernels.original (profile rest) capacityBounds witnessInitial left _
    FPSource.original_source rfl ran
  exact ⟨left,h.1,h.2,value⟩

theorem candidate_runs (rest : Algebra Carrier) :
    ∃ right, ScheduleSafe capacityBounds [{kernel:=Kernels.candidate,backend:=profile rest,pids:=fun _=>0}] witnessInitial ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=profile rest,pids:=fun _=>0}] witnessInitial=some right ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 candidateResult) := by
  obtain ⟨right,ran,value⟩ := full_trace rest Bool.true 16 (by decide) capacityBounds fit witnessInitial witness_sparse
  have h := bind_source_trace Kernels.candidate (profile rest) capacityBounds witnessInitial right _
    FPSource.candidate_source rfl ran
  exact ⟨right,h.1,h.2,value⟩

theorem output_words_differ : Cell.mk .bf16 (value16 originalResult)≠Cell.mk .bf16 (value16 candidateResult) := by
  intro same
  exact different (congrArg (fun c : Cell Carrier=>(c.read .bf16).1) same)

#axiomsClean original_runs
#axiomsClean candidate_runs
#axiomsClean output_words_differ
end
end VeriTile.Bench.BugDetection.moe__scale3.FPWitness

import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.OriginalOutput
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.CandidateOutput
namespace VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FPWitness
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.TEMlaPair
open VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

attribute [local irreducible] selected ComputeKernel.surfaceBody

theorem original_runs (rest : Algebra Carrier) :
    ∃ left, ScheduleSafe bounds [{kernel:=Kernels.original,backend:=selected rest,pids:=fun _=>0}] initial ∧
      runSchedule [{kernel:=Kernels.original,backend:=selected rest,pids:=fun _=>0}] initial=some left ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 nan16) := by
  obtain ⟨state,scoreTrace,words,inputs⟩ := dvalue_original_scores rest initial initial_q initial_k initial_v
  obtain ⟨left,suffix,first⟩ := dvalue_original_output rest state words inputs
  have program : Trace (selected rest) bounds Kernels.original.surfaceBody initial left := by
    rw [value_original_source]
    simpa only [originalScorePrefix,dvalueOriginalSuffix,List.append_assoc] using scoreTrace.concat suffix
  have h := bind_source_trace Kernels.original (selected rest) bounds initial left
    Kernels.original.surfaceBody rfl (by rfl) program
  exact ⟨left,h.1,h.2,first⟩

theorem candidate_runs (rest : Algebra Carrier) :
    ∃ right, ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=selected rest,pids:=fun _=>0}] initial ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=selected rest,pids:=fun _=>0}] initial=some right ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 zero16) := by
  obtain ⟨state,scoreTrace,words,inputs⟩ := dvalue_candidate_scores rest initial initial_q initial_k initial_v
  obtain ⟨right,suffix,first⟩ := dvalue_candidate_output rest state words inputs
  have program : Trace (selected rest) bounds Kernels.candidate.surfaceBody initial right := by
    rw [value_candidate_source]
    simpa only [candidateScorePrefix,dvalueCandidateSuffix,List.append_assoc] using scoreTrace.concat suffix
  have h := bind_source_trace Kernels.candidate (selected rest) bounds initial right
    Kernels.candidate.surfaceBody rfl (by rfl) program
  exact ⟨right,h.1,h.2,first⟩

theorem words_differ : Cell.mk .bf16 (value16 nan16) ≠ Cell.mk .bf16 (value16 zero16) := by
  intro same
  have sameWord := congrArg (fun c : Cell Carrier => (c.read .bf16).1) same
  exact (show nan16≠zero16 by decide +kernel) sameWord

#axiomsClean original_runs
#axiomsClean candidate_runs
#axiomsClean words_differ
end
end VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FPWitness

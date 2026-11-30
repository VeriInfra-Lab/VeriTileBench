import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.FinalWords
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientQueryDenseStages
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientOriginalReady
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCandidateReady
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
namespace VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dq.FPWitness
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.TEMlaPair
open VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 26000000

attribute [local irreducible] selected ComputeKernel.surfaceBody

private theorem first_dot_address : TiledDot.offset [128,192] 0 ((0 : Fin 128),(0 : Fin 192),PUnit.unit)=0 := by
  rw [queryOriginal12_offset]
  rfl

theorem original_runs (rest : Algebra Carrier) :
    ∃ left, ScheduleSafe bounds [{kernel:=Kernels.original,backend:=selected rest,pids:=fun _=>0}] initial ∧
      runSchedule [{kernel:=Kernels.original,backend:=selected rest,pids:=fun _=>0}] initial=some left ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 nan16) := by
  obtain ⟨s11,t11,gradients,initials⟩ := original_gradient_prefix rest initial gradient_inputs
  obtain ⟨s12,t12,_,stored⟩ := queryOriginal12_execution rest s11 gradientBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨left,t13,out,_⟩ := queryOriginal13_stage rest s12 196608 (by decide +kernel) queryOriginal13_width.symm
  have dot := (stored 0 (by decide) ((0 : Fin 128),(0 : Fin 192),PUnit.unit)).trans
    (queryOriginal12_first rest s11 gradients initials)
  rw [first_dot_address] at dot
  have first : left.mem "out" 0=Cell.mk .bf16 (value16 nan16) := by
    refine (out (0 : Fin 196608)).trans ?_
    change Cell.mk .bf16 ((s12.mem "vbmm_3" 0).read .bf16)=_
    rw [readCell dot]
  have code : Trace (selected rest) bounds Kernels.original.surfaceBody initial left := by
    rw [query_original_source]
    simpa only [originalGradientPrefix,originalScorePrefix,originalGradientMiddle,List.append_assoc]
      using (t11.concat t12).concat t13
  have h := bind_source_trace Kernels.original (selected rest) bounds initial left
    Kernels.original.surfaceBody rfl (by rfl) code
  exact ⟨left,h.1,h.2,first⟩

theorem candidate_runs (rest : Algebra Carrier) :
    ∃ right, ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=selected rest,pids:=fun _=>0}] initial ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=selected rest,pids:=fun _=>0}] initial=some right ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 zero16) := by
  obtain ⟨s11,t11,gradients,_,widened⟩ := candidate_gradient_prefix rest initial gradient_inputs
  obtain ⟨s12,t12,_,stored⟩ := queryCandidate12_execution rest s11 gradientBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s13,t13,converted,_⟩ := queryCandidate13_stage rest s12 196608 (by decide +kernel) queryCandidate13_width.symm
  obtain ⟨right,t14,out,_⟩ := queryCandidate14_stage rest s13 196608 (by decide +kernel) queryCandidate14_width.symm
  have dot := (stored 0 (by decide) ((0 : Fin 128),(0 : Fin 192),PUnit.unit)).trans
    (queryCandidate12_first rest s11 gradients widened)
  rw [first_dot_address] at dot
  have casted : s13.mem "candidate_vto_copy_4" 0=Cell.mk .bf16 (value16 zero16) := by
    refine (converted (0 : Fin 196608)).trans ?_
    change Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s12.mem "candidate_vbmm_3" 0).read .real))=_
    rw [readCell dot,VeriTile.Triton.FP.TEMlaPair.Forward.cast_narrow,narrow_zero]
  have first : right.mem "out" 0=Cell.mk .bf16 (value16 zero16) := by
    refine (out (0 : Fin 196608)).trans ?_
    change Cell.mk .bf16 ((s13.mem "candidate_vto_copy_4" 0).read .bf16)=_
    rw [readCell casted]
  have code : Trace (selected rest) bounds Kernels.candidate.surfaceBody initial right := by
    rw [query_candidate_source]
    simpa only [candidateGradientPrefix,candidateScorePrefix,candidateGradientMiddle,List.append_assoc]
      using ((t11.concat t12).concat t13).concat t14
  have h := bind_source_trace Kernels.candidate (selected rest) bounds initial right
    Kernels.candidate.surfaceBody rfl (by rfl) code
  exact ⟨right,h.1,h.2,first⟩

theorem words_differ : Cell.mk .bf16 (value16 nan16) ≠ Cell.mk .bf16 (value16 zero16) := by
  intro same
  have sameWord := congrArg (fun c : Cell Carrier => (c.read .bf16).1) same
  exact (show nan16≠zero16 by decide +kernel) sameWord

#axiomsClean original_runs
#axiomsClean candidate_runs
#axiomsClean words_differ
end
end VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dq.FPWitness

import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.StageFailureOriginal
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.StageFailureCandidate
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.Source
namespace VeriTile.Triton.FP.FusedRouteBias.Rows17
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000

private theorem simple_original_parts : VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_simple.Kernels.original.surfaceBody =
    (Simple.original0.surfaceBody ++ Simple.original1.surfaceBody ++ Simple.original2.surfaceBody ++ Simple.original3.surfaceBody) ++ (indexPutOriginal 128 .simple).surfaceBody ++ (Simple.original5.surfaceBody ++ Simple.original6.surfaceBody ++ Simple.original7.surfaceBody ++ Simple.original8.surfaceBody ++ Simple.original9.surfaceBody ++ Simple.original10.surfaceBody ++ Simple.original11.surfaceBody ++ Simple.original12.surfaceBody ++ Simple.original13.surfaceBody ++ Simple.original14.surfaceBody ++ Simple.original15.surfaceBody ++ Simple.original16.surfaceBody ++ Simple.original17.surfaceBody) := rfl

theorem simple_original_failure (rest : Algebra Value32) (s : State Value32) :
    run (selected rest) VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_simple.Kernels.original.surfaceBody s=none := by
  rw [simple_original_parts,List.append_assoc,run_append]
  have failed (t : State Value32) : run (selected rest) (indexPutOriginal 128 .simple).surfaceBody t=none :=
    index_put_original_failure rest 128 .simple t
  have suffixFails (t : State Value32) :
      run (selected rest) ((indexPutOriginal 128 .simple).surfaceBody ++ (Simple.original5.surfaceBody ++ Simple.original6.surfaceBody ++ Simple.original7.surfaceBody ++ Simple.original8.surfaceBody ++ Simple.original9.surfaceBody ++ Simple.original10.surfaceBody ++ Simple.original11.surfaceBody ++ Simple.original12.surfaceBody ++ Simple.original13.surfaceBody ++ Simple.original14.surfaceBody ++ Simple.original15.surfaceBody ++ Simple.original16.surfaceBody ++ Simple.original17.surfaceBody)) t=none := by
    rw [run_append,failed]
    rfl
  simp only [suffixFails]
  cases run (selected rest) (Simple.original0.surfaceBody ++ Simple.original1.surfaceBody ++ Simple.original2.surfaceBody ++ Simple.original3.surfaceBody) s <;> rfl

#axiomsClean simple_original_failure

private theorem simple_candidate_parts : VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_simple.Kernels.candidate.surfaceBody =
    (Simple.candidate0.surfaceBody ++ Simple.candidate1.surfaceBody ++ Simple.candidate2.surfaceBody) ++ (indexPutCandidate 128 .simple).surfaceBody ++ (Simple.candidate4.surfaceBody ++ Simple.candidate5.surfaceBody ++ Simple.candidate6.surfaceBody ++ Simple.candidate7.surfaceBody ++ Simple.candidate8.surfaceBody ++ Simple.candidate9.surfaceBody ++ Simple.candidate10.surfaceBody ++ Simple.candidate11.surfaceBody ++ Simple.candidate12.surfaceBody ++ Simple.candidate13.surfaceBody ++ Simple.candidate14.surfaceBody) := rfl

theorem simple_candidate_failure (rest : Algebra Value32) (s : State Value32) :
    run (selected rest) VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_simple.Kernels.candidate.surfaceBody s=none := by
  rw [simple_candidate_parts,List.append_assoc,run_append]
  have failed (t : State Value32) : run (selected rest) (indexPutCandidate 128 .simple).surfaceBody t=none :=
    index_put_candidate_failure rest 128 .simple t
  have suffixFails (t : State Value32) :
      run (selected rest) ((indexPutCandidate 128 .simple).surfaceBody ++ (Simple.candidate4.surfaceBody ++ Simple.candidate5.surfaceBody ++ Simple.candidate6.surfaceBody ++ Simple.candidate7.surfaceBody ++ Simple.candidate8.surfaceBody ++ Simple.candidate9.surfaceBody ++ Simple.candidate10.surfaceBody ++ Simple.candidate11.surfaceBody ++ Simple.candidate12.surfaceBody ++ Simple.candidate13.surfaceBody ++ Simple.candidate14.surfaceBody)) t=none := by
    rw [run_append,failed]
    rfl
  simp only [suffixFails]
  cases run (selected rest) (Simple.candidate0.surfaceBody ++ Simple.candidate1.surfaceBody ++ Simple.candidate2.surfaceBody) s <;> rfl

#axiomsClean simple_candidate_failure


end
end VeriTile.Triton.FP.FusedRouteBias.Rows17

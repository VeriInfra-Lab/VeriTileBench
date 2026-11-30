import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.StageFailureOriginal
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.StageFailureCandidate
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_optimized.Proofs.FP.Source
namespace VeriTile.Triton.FP.FusedRouteBias.Rows17
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000

private theorem optimized_original_parts : VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.Kernels.original.surfaceBody =
    (Optimized.original0.surfaceBody ++ Optimized.original1.surfaceBody ++ Optimized.original2.surfaceBody ++ Optimized.original3.surfaceBody) ++ (indexPutOriginal 128 .optimized).surfaceBody ++ (Optimized.original5.surfaceBody ++ Optimized.original6.surfaceBody ++ Optimized.original7.surfaceBody ++ Optimized.original8.surfaceBody ++ Optimized.original9.surfaceBody ++ Optimized.original10.surfaceBody ++ Optimized.original11.surfaceBody ++ Optimized.original12.surfaceBody ++ Optimized.original13.surfaceBody ++ Optimized.original14.surfaceBody ++ Optimized.original15.surfaceBody ++ Optimized.original16.surfaceBody ++ Optimized.original17.surfaceBody) := rfl

theorem optimized_original_failure (rest : Algebra Value32) (s : State Value32) :
    run (selected rest) VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.Kernels.original.surfaceBody s=none := by
  rw [optimized_original_parts,List.append_assoc,run_append]
  have failed (t : State Value32) : run (selected rest) (indexPutOriginal 128 .optimized).surfaceBody t=none :=
    index_put_original_failure rest 128 .optimized t
  have suffixFails (t : State Value32) :
      run (selected rest) ((indexPutOriginal 128 .optimized).surfaceBody ++ (Optimized.original5.surfaceBody ++ Optimized.original6.surfaceBody ++ Optimized.original7.surfaceBody ++ Optimized.original8.surfaceBody ++ Optimized.original9.surfaceBody ++ Optimized.original10.surfaceBody ++ Optimized.original11.surfaceBody ++ Optimized.original12.surfaceBody ++ Optimized.original13.surfaceBody ++ Optimized.original14.surfaceBody ++ Optimized.original15.surfaceBody ++ Optimized.original16.surfaceBody ++ Optimized.original17.surfaceBody)) t=none := by
    rw [run_append,failed]
    rfl
  simp only [suffixFails]
  cases run (selected rest) (Optimized.original0.surfaceBody ++ Optimized.original1.surfaceBody ++ Optimized.original2.surfaceBody ++ Optimized.original3.surfaceBody) s <;> rfl

#axiomsClean optimized_original_failure
private theorem optimized_candidate_parts : VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.Kernels.candidate.surfaceBody =
    (Optimized.candidate0.surfaceBody ++ Optimized.candidate1.surfaceBody ++ Optimized.candidate2.surfaceBody) ++ (indexPutCandidate 128 .optimized).surfaceBody ++ (Optimized.candidate4.surfaceBody ++ Optimized.candidate5.surfaceBody ++ Optimized.candidate6.surfaceBody ++ Optimized.candidate7.surfaceBody ++ Optimized.candidate8.surfaceBody ++ Optimized.candidate9.surfaceBody ++ Optimized.candidate10.surfaceBody ++ Optimized.candidate11.surfaceBody ++ Optimized.candidate12.surfaceBody ++ Optimized.candidate13.surfaceBody ++ Optimized.candidate14.surfaceBody) := rfl

theorem optimized_candidate_failure (rest : Algebra Value32) (s : State Value32) :
    run (selected rest) VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.Kernels.candidate.surfaceBody s=none := by
  rw [optimized_candidate_parts,List.append_assoc,run_append]
  have failed (t : State Value32) : run (selected rest) (indexPutCandidate 128 .optimized).surfaceBody t=none :=
    index_put_candidate_failure rest 128 .optimized t
  have suffixFails (t : State Value32) :
      run (selected rest) ((indexPutCandidate 128 .optimized).surfaceBody ++ (Optimized.candidate4.surfaceBody ++ Optimized.candidate5.surfaceBody ++ Optimized.candidate6.surfaceBody ++ Optimized.candidate7.surfaceBody ++ Optimized.candidate8.surfaceBody ++ Optimized.candidate9.surfaceBody ++ Optimized.candidate10.surfaceBody ++ Optimized.candidate11.surfaceBody ++ Optimized.candidate12.surfaceBody ++ Optimized.candidate13.surfaceBody ++ Optimized.candidate14.surfaceBody)) t=none := by
    rw [run_append,failed]
    rfl
  simp only [suffixFails]
  cases run (selected rest) (Optimized.candidate0.surfaceBody ++ Optimized.candidate1.surfaceBody ++ Optimized.candidate2.surfaceBody) s <;> rfl

#axiomsClean optimized_candidate_failure

end
end VeriTile.Triton.FP.FusedRouteBias.Rows17

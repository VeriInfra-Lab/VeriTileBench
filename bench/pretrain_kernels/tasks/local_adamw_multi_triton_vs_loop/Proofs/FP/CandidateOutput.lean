import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateLast

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem candidate_gather_word (rest : Algebra Word) (s : State Word)
    (h : s.mem "candidate_vfma_6" 0=Cell.mk .real posZero) :
    ((candidate384Execution rest s).finish.mem "candidate_vstack" 0)=Cell.mk .real posZero := by
  simp only [candidate384Execution,candidate384Run]
  rw [dense_at 16384 "candidate_vstack" _ _ 0 (by decide)]
  simp [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    bop,model_load,id_eq,model_cast32,Cell.read_same,h,natLt]

theorem candidate_output_word (rest : Algebra Word) (s : State Word)
    (h : s.mem "candidate_vstack" 0=Cell.mk .real posZero) :
    ((candidate385Execution rest s).finish.mem "out" 0)=Cell.mk .real posZero := by
  simp only [candidate385Execution,candidate385Run]
  rw [dense_at 16384 "out" _ _ 0 (by decide)]
  simp [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    bop,model_load,id_eq,Cell.read_same,h]

#axiomsClean candidate_gather_word
#axiomsClean candidate_output_word

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

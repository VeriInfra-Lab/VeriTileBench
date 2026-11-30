import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalLast

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem original_gather_word (rest : Algebra Word) (s : State Word)
    (h : s.mem "vaddcdiv" 0=Cell.mk .real negZero) :
    ((original288Execution rest s).finish.mem "vstack" 0)=Cell.mk .real negZero := by
  simp only [original288Execution,original288Run]
  rw [dense_at 16384 "vstack" _ _ 0 (by decide)]
  simp [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    bop,model_load,id_eq,model_cast32,Cell.read_same,h,natLt]

theorem original_output_word (rest : Algebra Word) (s : State Word)
    (h : s.mem "vstack" 0=Cell.mk .real negZero) :
    ((original289Execution rest s).finish.mem "out" 0)=Cell.mk .real negZero := by
  simp only [original289Execution,original289Run]
  rw [dense_at 16384 "out" _ _ 0 (by decide)]
  simp [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    bop,model_load,id_eq,Cell.read_same,h]

#axiomsClean original_gather_word
#axiomsClean original_output_word

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph

import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.FrequencyExecution
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal24
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientOriginal25
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate24
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate25
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate26
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate27
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MLARotary.Prefix (selected literalProfile)
open VeriTile.Triton.FP.RopeLayout (model phaseBase)
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 minus64 castZero)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

attribute [local irreducible] List.finRange TileShape.allIndices

private theorem read_bf16 (w : Word) : (Cell.mk .bf16 w).read .bf16=w := by
  simp [Cell.read]

theorem original_join (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word)
    (bits : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    (runOriginal24 rest rows s).val.mem "vcat_8" 0=Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal24]
  rw [PointwiseScratch.dense_at rows "vcat_8" _ _ 0 positive]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read_bf16,bits,model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    castZero]

theorem original_publish (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word) (bits : s.mem "vcat_8" 0=Cell.mk .bf16 (store16 minus16)) :
    (runOriginal25 rest rows s).val.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal25]
  rw [PointwiseScratch.dense_at rows "out" _ _ 0 positive]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read_bf16,bits]

theorem candidate_padding (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word) :
    (runCandidate24 (selected rest) rows s).val.mem "candidate_vslice_backward_2" 0=
      Cell.mk .bf16 (store16 plus16) := by
  have distinct : (store32 (FP.Value.zero .fp32)).binary64≠minus64 := by decide +kernel
  have narrowed : FP.cast .bf16 .ieeeValue (store32 (FP.Value.zero .fp32)).f32=plus16 := by decide +kernel
  simp only [runCandidate24]
  rw [PointwiseScratch.dense_at rows "candidate_vslice_backward_2" _ _ 0 positive]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,model,phaseBase,graphModel,graphScalar,selected,literalProfile,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    castZero]
  all_goals norm_num [distinct,narrowed]

theorem candidate_copy (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word)
    (bits : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    (runCandidate25 rest rows s).val.mem "candidate_vslice_backward_3" 0=Cell.mk .bf16 (store16 minus16) := by
  simp only [runCandidate25]
  rw [PointwiseScratch.dense_at rows "candidate_vslice_backward_3" _ _ 0 positive]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read_bf16,bits,model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    castZero]

theorem candidate_merge (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word)
    (pad : s.mem "candidate_vslice_backward_2" 0=Cell.mk .bf16 (store16 plus16))
    (bits : s.mem "candidate_vslice_backward_3" 0=Cell.mk .bf16 (store16 minus16)) :
    (runCandidate26 rest rows s).val.mem "candidate_vadd_5" 0=Cell.mk .bf16 (store16 plus16) := by
  have rounded : FP.add .ieeeValue plus16 minus16=plus16 := by decide +kernel
  simp only [runCandidate26]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_5" _ _ 0 positive]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read_bf16,pad,bits,model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    castZero,rounded]
  exact congrArg store16 rounded

theorem candidate_publish (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word)
    (bits : s.mem "candidate_vadd_5" 0=Cell.mk .bf16 (store16 plus16)) :
    (runCandidate27 rest rows s).val.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate27]
  rw [PointwiseScratch.dense_at rows "out" _ _ 0 positive]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read_bf16,bits]

#axiomsClean original_join
#axiomsClean original_publish
#axiomsClean candidate_padding
#axiomsClean candidate_copy
#axiomsClean candidate_merge
#axiomsClean candidate_publish
end
end VeriTile.Triton.FP.MLARotary.QueryGradient

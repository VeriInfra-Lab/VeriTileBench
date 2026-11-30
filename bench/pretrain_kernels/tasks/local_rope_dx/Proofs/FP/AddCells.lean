import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail18
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail19
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail20
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.Tail21
import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.MaskedCells
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem original_sum18 (rest : Algebra Word) (rows : Nat) (fits : rows≤524288)
    (s : State Word) (i : Fin rows) :
    (runOriginal18 rest rows s).val.mem "vadd_2" i.val =
      Cell.mk .bf16 (store16 (bfAdd ((s.mem "vslice_backward" i.val).read .bf16).bf
        ((s.mem "vslice_backward_1" i.val).read .bf16).bf)) := by
  simp only [runOriginal18]
  rw [PointwiseScratch.dense_at rows "vadd_2" _ _ _ i.isLt]
  have physical := input_index i.val (i.isLt.trans_le fits)
  dsimp only [inputLayout,inputCoordinates] at physical
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero,physical]

#axiomsClean original_sum18

theorem original_sum20 (rest : Algebra Word) (rows : Nat) (fits : rows≤524288)
    (s : State Word) (i : Fin rows) :
    (runOriginal20 rest rows s).val.mem "vadd_3" i.val =
      Cell.mk .bf16 (store16 (bfAdd ((s.mem "vadd_2" i.val).read .bf16).bf
        ((s.mem "vmul_10" i.val).read .bf16).bf)) := by
  simp only [runOriginal20]
  rw [PointwiseScratch.dense_at rows "vadd_3" _ _ _ i.isLt]
  have physical := input_index i.val (i.isLt.trans_le fits)
  dsimp only [inputLayout,inputCoordinates] at physical
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero,physical]

#axiomsClean original_sum20

theorem candidate_sum17 (rest : Algebra Word) (rows : Nat) (fits : rows≤524288)
    (s : State Word) (i : Fin rows) :
    (runCandidate17 rest rows s).val.mem "candidate_vadd_1" i.val =
      Cell.mk .bf16 (store16 (bfAdd ((s.mem "candidate_vcat_3" i.val).read .bf16).bf
        ((s.mem "candidate_vmul_8" i.val).read .bf16).bf)) := by
  simp only [runCandidate17]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_1" _ _ _ i.isLt]
  have physical := position_index i.val (i.isLt.trans_le fits)
  dsimp only [positionLayout,positionCoordinates] at physical
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero,physical]

#axiomsClean candidate_sum17

theorem candidate_sum19 (rest : Algebra Word) (rows : Nat) (fits : rows≤524288)
    (s : State Word) (i : Fin rows) :
    (runCandidate19 rest rows s).val.mem "candidate_vadd_2" i.val =
      Cell.mk .bf16 (store16 (bfAdd ((s.mem "candidate_vslice_backward" i.val).read .bf16).bf
        ((s.mem "candidate_vadd_1" i.val).read .bf16).bf)) := by
  simp only [runCandidate19]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_2" _ _ _ i.isLt]
  have physical := position_index i.val (i.isLt.trans_le fits)
  dsimp only [positionLayout,positionCoordinates] at physical
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero,physical]

#axiomsClean candidate_sum19


theorem candidate_padding (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runCandidate18 rest rows s).val.mem "candidate_vslice_backward" i.val =
      Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate18]
  rw [PointwiseScratch.dense_at rows "candidate_vslice_backward" _ _ _ i.isLt]
  have h := Nat.mod_lt i.val (by decide : 0<128)
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    model,phaseBase,graphModel,graphScalar,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,
    VeriTile.Triton.FP.PermutePair.castZero,h]
  norm_num
  have impossible := Nat.not_le_of_lt h
  simp only [Nat.mod_one,and_true,if_neg impossible,if_neg zero_not_negative_encoding,narrow_positive_zero]

#axiomsClean candidate_padding
end
end VeriTile.Triton.FP.RopeLayout.Gradient

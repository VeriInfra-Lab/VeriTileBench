import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal24
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate24
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired24 (rest : Algebra Word) (s t : State Word)
    (read0 : Paired8 "vslice_backward" "candidate_vslice_backward" s t)
    (read1 : Paired8 "vslice_backward_1" "candidate_vslice_backward_1" s t)
    : Paired8 "vadd_4" "candidate_vadd_4" (runOriginal24 rest 2048 s).val (runCandidate24 rest 2048 t).val := by
  intro b r i
  have old := old8_coordinates b r i
  have new := new8_coordinates b r i
  have linked0 := read0 b r i
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk] at linked0
  have linked1 := read1 b r i
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk] at linked1
  simp only [runOriginal24,runCandidate24]
  rw [PointwiseScratch.dense_at 2048 "vadd_4" _ _ _ (old8 b r i).isLt,
      PointwiseScratch.dense_at 2048 "candidate_vadd_4" _ _ _ (new8 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    linked0,linked1]
  try rfl

#axiomsClean paired24
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

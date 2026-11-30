import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal17
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate17
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired17 (rest : Algebra Word) (s t : State Word)
    (read0 : Paired8 "vsum_1" "candidate_vsum_1" s t)
    : Paired4 "vneg" "candidate_vneg" (runOriginal17 rest 1024 s).val (runCandidate17 rest 1024 t).val := by
  intro b r i
  have old := old4_coordinates b r i
  have new := new4_coordinates b r i
  have linked0 := read0 b r (low i)
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk] at linked0
  simp only [runOriginal17,runCandidate17]
  rw [PointwiseScratch.dense_at 1024 "vneg" _ _ _ (old4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vneg" _ _ _ (new4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    linked0]
  try rfl

#axiomsClean paired17
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

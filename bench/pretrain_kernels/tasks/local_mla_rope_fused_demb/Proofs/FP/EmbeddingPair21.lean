import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal21
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate21
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired21 (rest : Algebra Word) (s t : State Word)
    (read0 : Paired4 "vmul_15" "candidate_vmul_13" s t)
    (read1 : Paired4 "vmul_18" "candidate_vmul_16" s t)
    : Paired4 "vadd_3" "candidate_vadd_3" (runOriginal21 rest 1024 s).val (runCandidate21 rest 1024 t).val := by
  intro b r i
  have old := old4_coordinates b r i
  have new := new4_coordinates b r i
  have linked0 := read0 b r i
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk] at linked0
  have linked1 := read1 b r i
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk] at linked1
  simp only [runOriginal21,runCandidate21]
  rw [PointwiseScratch.dense_at 1024 "vadd_3" _ _ _ (old4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vadd_3" _ _ _ (new4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    linked0,linked1]
  try rfl

#axiomsClean paired21
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

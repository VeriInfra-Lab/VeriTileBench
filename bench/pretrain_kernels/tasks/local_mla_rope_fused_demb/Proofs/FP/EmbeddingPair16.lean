import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal16
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate16
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired16 (rest : Algebra Word) (s t : State Word)
    (read0 : Paired8 "vsum_1" "candidate_vsum_1" s t)
    (read1 : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : Paired4 "vmul_16" "candidate_vmul_14" (runOriginal16 rest 1024 s).val (runCandidate16 rest 1024 t).val := by
  intro b r i
  have old := old4_coordinates b r i
  have new := new4_coordinates b r i
  have linked0 := read0 b r (high i)
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk] at linked0
  simp only [←Nat.add_assoc] at linked0
  have linked1 := read1 r i (1:Fin 2)
  simp only [show (1:Fin 2).val=1 by rfl,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at linked1
  simp only [runOriginal16,runCandidate16]
  rw [PointwiseScratch.dense_at 1024 "vmul_16" _ _ _ (old4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vmul_14" _ _ _ (new4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    linked0,linked1]
  try rfl

#axiomsClean paired16
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

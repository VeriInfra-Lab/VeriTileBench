import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal23
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate23
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired23 (rest : Algebra Word) (s t : State Word)
    (read0 : Paired4 "vadd_3" "candidate_vadd_3" s t)
    : Paired8 "vslice_backward_1" "candidate_vslice_backward_1" (runOriginal23 rest 2048 s).val (runCandidate23 rest 2048 t).val := by
  intro b r i
  have old := old8_coordinates b r i
  have new := new8_coordinates b r i
  let gather : Fin 4 := ⟨((i.val)/2)%4,Nat.mod_lt _ (by decide)⟩
  have linked0 := read0 b r gather
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk,gather] at linked0
  simp only [runOriginal23,runCandidate23]
  rw [PointwiseScratch.dense_at 2048 "vslice_backward_1" _ _ _ (old8 b r i).isLt,
      PointwiseScratch.dense_at 2048 "candidate_vslice_backward_1" _ _ _ (new8 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    linked0]
  have parity : (old8 b r i).val%2=(new8 b r i).val%2 := by
    simp only [old8,new8,Fin.val_mk]
    omega
  rw [parity]

#axiomsClean paired23
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

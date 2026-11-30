import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal22
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate22
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired22 (rest : Algebra Word) (s t : State Word)
    (read0 : Paired4 "vadd_2" "candidate_vadd_2" s t)
    : Paired8 "vslice_backward" "candidate_vslice_backward" (runOriginal22 rest 2048 s).val (runCandidate22 rest 2048 t).val := by
  intro b r i
  have old := old8_coordinates b r i
  have new := new8_coordinates b r i
  let gather : Fin 4 := ⟨((i.val-1)/2)%4,Nat.mod_lt _ (by decide)⟩
  have linked0 := read0 b r gather
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk,gather] at linked0
  simp only [runOriginal22,runCandidate22]
  rw [PointwiseScratch.dense_at 2048 "vslice_backward" _ _ _ (old8 b r i).isLt,
      PointwiseScratch.dense_at 2048 "candidate_vslice_backward" _ _ _ (new8 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    linked0]
  try rfl

#axiomsClean paired22
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

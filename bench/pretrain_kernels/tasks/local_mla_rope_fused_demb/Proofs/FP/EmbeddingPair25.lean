import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal25
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate25
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired25 (rest : Algebra Word) (s t : State Word)
    (read0 : Paired8 "vadd_4" "candidate_vadd_4" s t)
    : ∀ off, off<2048 → (runOriginal25 rest 2048 s).val.mem "out" off=
      (runCandidate25 rest 2048 t).val.mem "out" off := by
  intro off fit
  let b : Fin 2 := ⟨off/1024%2,by omega⟩
  let r : Fin 128 := ⟨off/8%128,by omega⟩
  let i : Fin 8 := ⟨off%8,by omega⟩
  have same : (old8 b r i).val=off := by simp only [old8,b,r,i,Fin.val_mk]; omega
  rw [← same]
  have old := old8_coordinates b r i
  have linked0 := read0 b r i
  simp only [old4,old8,new4,new8,high,low,Fin.val_mk] at linked0
  simp only [runOriginal25,runCandidate25]
  rw [PointwiseScratch.dense_at 2048 "out" _ _ _ (old8 b r i).isLt,
      PointwiseScratch.dense_at 2048 "out" _ _ _ (old8 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,old.1,old.2.1,old.2.2,
    linked0]
  try rfl

#axiomsClean paired25
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

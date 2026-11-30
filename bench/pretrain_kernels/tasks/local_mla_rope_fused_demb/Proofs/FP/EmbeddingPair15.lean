import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientOriginal15
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingGradientCandidate15
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired15 (rest : Algebra Word) (s t : State Word)
    (inputs : Paired8 "vsum_1" "candidate_vsum_1" s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t) :
    Paired4 "vmul_15" "candidate_vmul_13"
      (runOriginal15 rest 1024 s).val (runCandidate15 rest 1024 t).val := by
  intro b r i
  have old := old4_coordinates b r i
  have new := new4_coordinates b r i
  have data := inputs b r (high i)
  have factors := sin r i (1 : Fin 2)
  simp only [old8,new8,high,Fin.val_mk] at data
  change s.mem "vto_copy_6" (r.val*8+i.val)=t.mem "candidate_vto_copy_2" (r.val*8+i.val+4) at factors
  simp only [runOriginal15,runCandidate15]
  rw [PointwiseScratch.dense_at 1024 "vmul_15" _ _ _ (old4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vmul_13" _ _ _ (new4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,id_eq,old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2]
  rw [show b.val * 1024 + r.val * 8 + i.val + 4 =
    b.val * 1024 + r.val * 8 + (i.val + 4) by omega, data, factors]
  rw [show r.val * 16 + b.val * 8 + (i.val + 4) =
    r.val * 16 + b.val * 8 + i.val + 4 by omega]

#axiomsClean paired15
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient

import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal26
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate27
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired26 (rest : Algebra Word) (s t : State Word)
    (a24 : K4 "vmul_13" "candidate_vmul_11" s t)
    (a25 : K4 "vmul_14" "candidate_vmul_12" s t)
    : K4 "vadd_1" "candidate_vadd_1" (runOriginal26 rest 1024 s).val (runCandidate27 rest 1024 t).val := by
  intro b r i
  have old := kOld4_coordinates b r i
  have new := kNew4_coordinates b r i
  have eqa24 := a24 b r i
  simp only [kOld4,kNew4,Fin.val_mk] at eqa24
  have eqa25 := a25 b r i
  simp only [kOld4,kNew4,Fin.val_mk] at eqa25
  simp only [runOriginal26,runCandidate27]
  rw [PointwiseScratch.dense_at 1024 "vadd_1" _ _ _ (kOld4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vadd_1" _ _ _ (kNew4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    eqa24,eqa25]
  try rfl

#axiomsClean paired26

end
end VeriTile.Triton.FP.MLARotary.Forward

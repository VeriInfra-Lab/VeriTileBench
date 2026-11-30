import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal23
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate24
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired23 (rest : Algebra Word) (s t : State Word)
    (a21 : K4 "vmul_11" "candidate_vmul_9" s t)
    (a22 : K4 "vmul_12" "candidate_vmul_10" s t)
    : K4 "vsub_1" "candidate_vsub_1" (runOriginal23 rest 1024 s).val (runCandidate24 rest 1024 t).val := by
  intro b r i
  have old := kOld4_coordinates b r i
  have new := kNew4_coordinates b r i
  have eqa21 := a21 b r i
  simp only [kOld4,kNew4,Fin.val_mk] at eqa21
  have eqa22 := a22 b r i
  simp only [kOld4,kNew4,Fin.val_mk] at eqa22
  simp only [runOriginal23,runCandidate24]
  rw [PointwiseScratch.dense_at 1024 "vsub_1" _ _ _ (kOld4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vsub_1" _ _ _ (kNew4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    eqa21,eqa22]
  try rfl

#axiomsClean paired23

end
end VeriTile.Triton.FP.MLARotary.Forward

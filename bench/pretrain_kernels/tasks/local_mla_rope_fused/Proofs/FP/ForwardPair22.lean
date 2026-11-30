import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal22
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate23
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired22 (rest : Algebra Word) (s t : State Word)
    (kInput : SameInput "input2" 2048 s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : K4 "vmul_12" "candidate_vmul_10" (runOriginal22 rest 1024 s).val (runCandidate23 rest 1024 t).val := by
  intro b r i
  have old := kOld4_coordinates b r i
  have new := kNew4_coordinates b r i
  have bFits := b.isLt
  have rFits := r.isLt
  have iFits := i.isLt
  have eqkInput := kInput (b.val*1024+r.val*8+i.val*2+1) (by omega)
  have eqsin := sin r i (0:Fin 2)
  simp only [show (0:Fin 2).val=0 by rfl,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at eqsin
  simp only [runOriginal22,runCandidate23]
  rw [PointwiseScratch.dense_at 1024 "vmul_12" _ _ _ (kOld4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vmul_10" _ _ _ (kNew4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    eqkInput,eqsin]
  try rfl

#axiomsClean paired22

end
end VeriTile.Triton.FP.MLARotary.Forward

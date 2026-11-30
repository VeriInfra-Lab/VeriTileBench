import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal24
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate25
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired24 (rest : Algebra Word) (s t : State Word)
    (kInput : SameInput "input2" 2048 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : K4 "vmul_13" "candidate_vmul_11" (runOriginal24 rest 1024 s).val (runCandidate25 rest 1024 t).val := by
  intro b r i
  have old := kOld4_coordinates b r i
  have new := kNew4_coordinates b r i
  have bFits := b.isLt
  have rFits := r.isLt
  have iFits := i.isLt
  have eqkInput := kInput (b.val*1024+r.val*8+i.val*2+1) (by omega)
  have eqcos := cos r i (1:Fin 2)
  simp only [show (1:Fin 2).val=1 by rfl,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at eqcos
  simp only [runOriginal24,runCandidate25]
  rw [PointwiseScratch.dense_at 1024 "vmul_13" _ _ _ (kOld4 b r i).isLt,
      PointwiseScratch.dense_at 1024 "candidate_vmul_11" _ _ _ (kNew4 b r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    eqkInput,eqcos]
  try rfl

#axiomsClean paired24

end
end VeriTile.Triton.FP.MLARotary.Forward

import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal18
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate18
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired18 (rest : Algebra Word) (s t : State Word)
    (qInput : SameInput "input0" 73728 s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : Q4 "vmul_10" "candidate_vmul_8" (runOriginal18 rest 12288 s).val (runCandidate18 rest 12288 t).val := by
  intro b h r i
  have old := qOld4_coordinates b h r i
  have new := qNew4_coordinates b h r i
  have bFits := b.isLt
  have hFits := h.isLt
  have rFits := r.isLt
  have iFits := i.isLt
  have eqqInput := qInput (b.val*36864+h.val*3072+r.val*24+i.val*2+16) (by omega)
  have eqsin := sin r i (1:Fin 2)
  simp only [show (1:Fin 2).val=1 by rfl,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at eqsin
  simp only [runOriginal18,runCandidate18]
  rw [PointwiseScratch.dense_at 12288 "vmul_10" _ _ _ (qOld4 b h r i).isLt,
      PointwiseScratch.dense_at 12288 "candidate_vmul_8" _ _ _ (qNew4 b h r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2.1,old.2.2.2,new.1,new.2.1,new.2.2.1,new.2.2.2,
    eqqInput,eqsin]
  try rfl

#axiomsClean paired18

end
end VeriTile.Triton.FP.MLARotary.Forward

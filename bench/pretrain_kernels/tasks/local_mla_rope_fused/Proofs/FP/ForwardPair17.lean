import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal17
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate17
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired17 (rest : Algebra Word) (s t : State Word)
    (qInput : SameInput "input0" 73728 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : Q4 "vmul_9" "candidate_vmul_7" (runOriginal17 rest 12288 s).val (runCandidate17 rest 12288 t).val := by
  intro b h r i
  have old := qOld4_coordinates b h r i
  have new := qNew4_coordinates b h r i
  have bFits := b.isLt
  have hFits := h.isLt
  have rFits := r.isLt
  have iFits := i.isLt
  have eqqInput := qInput (b.val*36864+h.val*3072+r.val*24+i.val*2+17) (by omega)
  have eqcos := cos r i (1:Fin 2)
  simp only [show (1:Fin 2).val=1 by rfl,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at eqcos
  simp only [runOriginal17,runCandidate17]
  rw [PointwiseScratch.dense_at 12288 "vmul_9" _ _ _ (qOld4 b h r i).isLt,
      PointwiseScratch.dense_at 12288 "candidate_vmul_7" _ _ _ (qNew4 b h r i).isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2.1,old.2.2.2,new.1,new.2.1,new.2.2.1,new.2.2.2,
    eqqInput,eqcos]
  try rfl

#axiomsClean paired17

end
end VeriTile.Triton.FP.MLARotary.Forward

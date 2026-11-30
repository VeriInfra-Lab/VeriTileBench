import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal20
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate20
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired20At (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (a16 : Q4 "vsub" "candidate_vsub" s t)
    (a19 : Q4 "vadd" "candidate_vadd" s t)
    (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 8)
    (leftFit : (qOld8 b h r i).val<rows) (rightFit : (qNew8 b h r i).val<rows) :
    (runOriginal20 rest rows s).val.mem "vcat_3" (qOld8 b h r i).val =
      (runCandidate20 rest rows t).val.mem "candidate_vcat_2" (qNew8 b h r i).val := by
  have old := qOld8_coordinates b h r i
  have new := qNew8_coordinates b h r i
  let l16 : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  have eqa16 := a16 b h r l16
  simp only [qOld4,qNew4,Fin.val_mk,l16] at eqa16
  let l19 : Fin 4 := ⟨(i.val-4)%4,Nat.mod_lt _ (by decide)⟩
  have eqa19 := a19 b h r l19
  simp only [qOld4,qNew4,Fin.val_mk,l19] at eqa19
  have oldMod4 : (qOld8 b h r i).val%4=i.val%4 := by
    simp only [qOld8,Fin.val_mk]
    omega
  have newMod4 : (qNew8 b h r i).val%4=i.val%4 := by
    simp only [qNew8,Fin.val_mk]
    omega
  simp only [runOriginal20,runCandidate20]
  rw [PointwiseScratch.dense_at rows "vcat_3" _ _ _ leftFit,
      PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ _ rightFit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,oldMod4,newMod4,
    old.1,old.2.1,old.2.2.1,old.2.2.2,new.1,new.2.1,new.2.2.1,new.2.2.2,
    eqa16,eqa19]
  try rfl


theorem paired20 (rest : Algebra Word) (s t : State Word)
    (a16 : Q4 "vsub" "candidate_vsub" s t)
    (a19 : Q4 "vadd" "candidate_vadd" s t)
    : Q8 "vcat_3" "candidate_vcat_2" (runOriginal20 rest 24576 s).val (runCandidate20 rest 24576 t).val := by
  intro b h r i
  exact paired20At rest 24576 s t a16 a19 b h r i (qOld8 b h r i).isLt (qNew8 b h r i).isLt

#axiomsClean paired20At
#axiomsClean paired20

end
end VeriTile.Triton.FP.MLARotary.Forward

import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal27
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate28
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired27At (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (a23 : K4 "vsub_1" "candidate_vsub_1" s t)
    (a26 : K4 "vadd_1" "candidate_vadd_1" s t)
    (b : Fin 2) (r : Fin 128) (i : Fin 8)
    (leftFit : (kOld8 b r i).val<rows) (rightFit : (kNew8 b r i).val<rows) :
    (runOriginal27 rest rows s).val.mem "vcat_4" (kOld8 b r i).val =
      (runCandidate28 rest rows t).val.mem "candidate_vcat_4" (kNew8 b r i).val := by
  have old := kOld8_coordinates b r i
  have new := kNew8_coordinates b r i
  let l23 : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  have eqa23 := a23 b r l23
  simp only [kOld4,kNew4,Fin.val_mk,l23] at eqa23
  let l26 : Fin 4 := ⟨(i.val-4)%4,Nat.mod_lt _ (by decide)⟩
  have eqa26 := a26 b r l26
  simp only [kOld4,kNew4,Fin.val_mk,l26] at eqa26
  have oldMod4 : (kOld8 b r i).val%4=i.val%4 := by
    simp only [kOld8,Fin.val_mk]
    omega
  have newMod4 : (kNew8 b r i).val%4=i.val%4 := by
    simp only [kNew8,Fin.val_mk]
    omega
  simp only [runOriginal27,runCandidate28]
  rw [PointwiseScratch.dense_at rows "vcat_4" _ _ _ leftFit,
      PointwiseScratch.dense_at rows "candidate_vcat_4" _ _ _ rightFit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,oldMod4,newMod4,
    old.1,old.2.1,old.2.2,new.1,new.2.1,new.2.2,
    eqa23,eqa26]
  try rfl


theorem paired27 (rest : Algebra Word) (s t : State Word)
    (a23 : K4 "vsub_1" "candidate_vsub_1" s t)
    (a26 : K4 "vadd_1" "candidate_vadd_1" s t)
    : K8 "vcat_4" "candidate_vcat_4" (runOriginal27 rest 2048 s).val (runCandidate28 rest 2048 t).val := by
  intro b r i
  exact paired27At rest 2048 s t a23 a26 b r i (kOld8 b r i).isLt (kNew8 b r i).isLt

#axiomsClean paired27At
#axiomsClean paired27

end
end VeriTile.Triton.FP.MLARotary.Forward

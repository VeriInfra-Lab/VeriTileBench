import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal29
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate29
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired29At (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (keyResidual : SameInput "input1" 98304 s t)
    (a27 : K8 "vcat_4" "candidate_vcat_4" s t)
    (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 24)
    (leftFit : (qOld24 b h r i).val<rows) (rightFit : (qNew24 b h r i).val<rows) :
    (runOriginal29 rest rows s).val.mem "vcat_6" (qOld24 b h r i).val =
      (runCandidate29 rest rows t).val.mem "candidate_vcat_5" (qNew24 b h r i).val := by
  have old := qOld24_coordinates b h r i
  have new := qNew24_coordinates b h r i
  have bFits := b.isLt
  have hFits := h.isLt
  have rFits := r.isLt
  have iFits := i.isLt
  have eqkeyResidual := keyResidual (b.val*49152+h.val*4096+r.val*32+i.val%32) (by omega)
  let l27 : Fin 8 := ⟨(i.val-16)%8,Nat.mod_lt _ (by decide)⟩
  have eqa27 := a27 b r l27
  simp only [kOld8,kNew8,Fin.val_mk,l27] at eqa27
  simp only [runOriginal29,runCandidate29]
  rw [PointwiseScratch.dense_at rows "vcat_6" _ _ _ leftFit,
      PointwiseScratch.dense_at rows "candidate_vcat_5" _ _ _ rightFit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2.1,old.2.2.2,new.1,new.2.1,new.2.2.1,new.2.2.2,
    eqkeyResidual,eqa27]
  try rfl


theorem paired29 (rest : Algebra Word) (s t : State Word)
    (keyResidual : SameInput "input1" 98304 s t)
    (a27 : K8 "vcat_4" "candidate_vcat_4" s t)
    : Q24 "vcat_6" "candidate_vcat_5" (runOriginal29 rest 73728 s).val (runCandidate29 rest 73728 t).val := by
  intro b h r i
  exact paired29At rest 73728 s t keyResidual a27 b h r i (qOld24 b h r i).isLt (qNew24 b h r i).isLt

#axiomsClean paired29At
#axiomsClean paired29

end
end VeriTile.Triton.FP.MLARotary.Forward

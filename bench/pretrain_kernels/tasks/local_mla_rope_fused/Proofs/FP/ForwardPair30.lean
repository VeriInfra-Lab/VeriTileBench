import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal30
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate30
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired30At (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (a28 : Q24 "vcat_5" "candidate_vcat_3" s t)
    (a29 : Q24 "vcat_6" "candidate_vcat_5" s t)
    (keyResidual : SameInput "input1" 98304 s t)
    (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 64)
    (leftFit : (qOld64 b h r i).val<rows) (rightFit : (qNew64 b h r i).val<rows) :
    (runOriginal30 rest rows s).val.mem "vcat_7" (qOld64 b h r i).val =
      (runCandidate30 rest rows t).val.mem "candidate_vcat_6" (qNew64 b h r i).val := by
  have old := qOld64_coordinates b h r i
  have new := qNew64_coordinates b h r i
  have bFits := b.isLt
  have hFits := h.isLt
  have rFits := r.isLt
  have iFits := i.isLt
  let l28 : Fin 24 := ⟨i.val%24,Nat.mod_lt _ (by decide)⟩
  have eqa28 := a28 b h r l28
  simp only [qOld24,qNew24,Fin.val_mk,l28] at eqa28
  let l29 : Fin 24 := ⟨(i.val-24)%24,Nat.mod_lt _ (by decide)⟩
  have eqa29 := a29 b h r l29
  simp only [qOld24,qNew24,Fin.val_mk,l29] at eqa29
  have eqkeyResidual := keyResidual (b.val*49152+h.val*4096+r.val*32+((i.val-48)+16)%32) (by omega)
  simp only [runOriginal30,runCandidate30]
  rw [PointwiseScratch.dense_at rows "vcat_7" _ _ _ leftFit,
      PointwiseScratch.dense_at rows "candidate_vcat_6" _ _ _ rightFit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2.1,old.2.2.2,new.1,new.2.1,new.2.2.1,new.2.2.2,
    eqa28,eqa29,eqkeyResidual]
  try rfl


theorem paired30 (rest : Algebra Word) (s t : State Word)
    (a28 : Q24 "vcat_5" "candidate_vcat_3" s t)
    (a29 : Q24 "vcat_6" "candidate_vcat_5" s t)
    (keyResidual : SameInput "input1" 98304 s t)
    : Q64 "vcat_7" "candidate_vcat_6" (runOriginal30 rest 196608 s).val (runCandidate30 rest 196608 t).val := by
  intro b h r i
  exact paired30At rest 196608 s t a28 a29 keyResidual b h r i (qOld64 b h r i).isLt (qNew64 b h r i).isLt

#axiomsClean paired30At
#axiomsClean paired30

end
end VeriTile.Triton.FP.MLARotary.Forward

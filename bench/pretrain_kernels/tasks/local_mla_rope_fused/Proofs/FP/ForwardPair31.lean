import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal31
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate31
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired31At (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (a30 : Q64 "vcat_7" "candidate_vcat_6" s t)
    (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 64)
    (leftFit : (qOld64 b h r i).val<rows) (rightFit : (qOld64 b h r i).val<rows) :
    (runOriginal31 rest rows s).val.mem "out" (qOld64 b h r i).val =
      (runCandidate31 rest rows t).val.mem "out" (qOld64 b h r i).val := by
  have old := qOld64_coordinates b h r i
  have eqa30 := a30 b h r i
  simp only [qOld64,qNew64,Fin.val_mk] at eqa30
  simp only [runOriginal31,runCandidate31]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ leftFit,
      PointwiseScratch.dense_at rows "out" _ _ _ rightFit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2.1,old.2.2.2,
    eqa30]
  try rfl


theorem paired31 (rest : Algebra Word) (s t : State Word)
    (a30 : Q64 "vcat_7" "candidate_vcat_6" s t)
    : ∀ j, j<196608 → (runOriginal31 rest 196608 s).val.mem "out" j=
      (runCandidate31 rest 196608 t).val.mem "out" j := by
  intro j hj
  let b : Fin 2 := ⟨j/98304%2,by omega⟩
  let h : Fin 12 := ⟨j/8192%12,by omega⟩
  let r : Fin 128 := ⟨j/64%128,by omega⟩
  let i : Fin 64 := ⟨j%64,by omega⟩
  have atJ : (qOld64 b h r i).val=j := by simp only [qOld64,b,h,r,i,Fin.val_mk]; omega
  rw [←atJ]
  exact paired31At rest 196608 s t a30 b h r i (qOld64 b h r i).isLt (qOld64 b h r i).isLt

#axiomsClean paired31At
#axiomsClean paired31

end
end VeriTile.Triton.FP.MLARotary.Forward

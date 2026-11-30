import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCoordinates
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardOriginal28
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardCandidate21
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem paired28At (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (qInput : SameInput "input0" 73728 s t)
    (a20 : Q8 "vcat_3" "candidate_vcat_2" s t)
    (b : Fin 2) (h : Fin 12) (r : Fin 128) (i : Fin 24)
    (leftFit : (qOld24 b h r i).val<rows) (rightFit : (qNew24 b h r i).val<rows) :
    (runOriginal28 rest rows s).val.mem "vcat_5" (qOld24 b h r i).val =
      (runCandidate21 rest rows t).val.mem "candidate_vcat_3" (qNew24 b h r i).val := by
  have old := qOld24_coordinates b h r i
  have new := qNew24_coordinates b h r i
  have bFits := b.isLt
  have hFits := h.isLt
  have rFits := r.isLt
  have iFits := i.isLt
  have eqqInput := qInput (b.val*36864+h.val*3072+r.val*24+i.val) (by omega)
  let l20 : Fin 8 := ⟨(i.val-16)%8,Nat.mod_lt _ (by decide)⟩
  have eqa20 := a20 b h r l20
  simp only [qOld8,qNew8,Fin.val_mk,l20] at eqa20
  simp only [runOriginal28,runCandidate21]
  rw [PointwiseScratch.dense_at rows "vcat_5" _ _ _ leftFit,
      PointwiseScratch.dense_at rows "candidate_vcat_3" _ _ _ rightFit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralFloorDiv,integralMod,numericEq,natLe,natLt,id_eq,Nat.sub_zero,
    old.1,old.2.1,old.2.2.1,old.2.2.2,new.1,new.2.1,new.2.2.1,new.2.2.2,
    eqqInput,eqa20]
  try rfl


theorem paired28 (rest : Algebra Word) (s t : State Word)
    (qInput : SameInput "input0" 73728 s t)
    (a20 : Q8 "vcat_3" "candidate_vcat_2" s t)
    : Q24 "vcat_5" "candidate_vcat_3" (runOriginal28 rest 73728 s).val (runCandidate21 rest 73728 t).val := by
  intro b h r i
  exact paired28At rest 73728 s t qInput a20 b h r i (qOld24 b h r i).isLt (qNew24 b h r i).isLt

#axiomsClean paired28At
#axiomsClean paired28

end
end VeriTile.Triton.FP.MLARotary.Forward

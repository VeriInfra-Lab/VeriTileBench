import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Inputs

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 12000000
attribute [local irreducible] List.finRange TileShape.allIndices

def OriginalWeights (s : State Word) : Prop :=
  ∀ j : Fin 256, s.mem "vto_copy_1" j.val=bf16Cell referenceNan

def ValueZeros (s : State Word) : Prop :=
  ∀ j, s.mem "input3" j=bf16Cell plus16

theorem dot_nan_weights {rows cols lanes : Nat} (depth : 0 < lanes)
    (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols])
    (row : Fin rows) (col : Fin cols)
    (probability : ∀ j : Fin lanes, (a (row,j,PUnit.unit)).bf=referenceNan)
    (values : ∀ j : Fin lanes, (b (j,col,PUnit.unit)).bf=plus16) :
    dotWords16 a b (row,col,PUnit.unit) = nan32 := by
  unfold dotWords16
  apply nan_products _ depth
  intro j
  rw [probability j,values j]
  exact value_products.1

theorem dot_finite_weights {rows cols lanes : Nat}
    (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols])
    (row : Fin rows) (col : Fin cols)
    (probability : ∀ j : Fin lanes, (a (row,j,PUnit.unit)).bf=finiteWeight)
    (values : ∀ j : Fin lanes, (b (j,col,PUnit.unit)).bf=plus16) :
    dotWords16 a b (row,col,PUnit.unit) = zero32 := by
  unfold dotWords16
  apply zero_products
  intro j
  rw [probability j,values j]
  exact value_products.2

theorem reference_value_product (rest : Algebra Word) (s : State Word)
    (weights : OriginalWeights s) (zeros : ValueZeros s) :
    dotCellOrig7 rest (queryMatrixOrig7 (lanes:=256) s 0) (keyMatrixOrig7 s 0)
      ((0:Fin 1),(0:Fin 512),PUnit.unit)=bf16Cell referenceNan := by
  have probability (j : Fin 256) :
      (queryMatrixOrig7 s 0 ((0:Fin 1),j,PUnit.unit)).bf=referenceNan := by
    have hj := j.isLt
    have addr : addressLeftOrig7 0 ((0:Fin 1),j,PUnit.unit)=j.val := by
      unfold addressLeftOrig7
      dsimp only
      simp only [Fin.val_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
      omega
    unfold queryMatrixOrig7
    rw [addr,weights j]
    rfl
  have value (j : Fin 256) :
      (keyMatrixOrig7 s 0 (j,(0:Fin 512),PUnit.unit)).bf=plus16 := by
    unfold keyMatrixOrig7
    rw [zeros _]
    rfl
  unfold dotCellOrig7
  rw [ordered_dot_bf16,dot_nan_weights (by decide) _ _ _ _ probability value]
  rfl

#axiomsClean dot_nan_weights
#axiomsClean dot_finite_weights
#axiomsClean reference_value_product
end
end VeriTile.Triton.FP.FA4MLA.Decode

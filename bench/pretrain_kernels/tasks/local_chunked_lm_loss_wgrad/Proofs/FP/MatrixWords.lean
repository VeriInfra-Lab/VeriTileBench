import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.MatrixWord

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (dotWords16 dotWords32 ordered_dot_bf16 ordered_dot_fp32 foldl_fixed)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

def inputWord (i : Nat) : FP.Value .bf16 :=
  if i % 64 = 0 then rowInput (i/64) else plus16

theorem zero_input_product (i : Nat) :
    FP.add .ieeeValue zero32
      (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (inputWord i)) zero32) = zero32 := by
  unfold inputWord
  split
  · exact zero_weight_product _
  · decide +kernel

theorem zeroLogit (rest : Algebra Word) {rows cols : Nat}
    (address : TileIndex [rows,64] → Nat) (i : TileIndex [rows,cols]) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (FA4MLA.arithmetic (elementary rest))) .bf16 .bf16 []
        (fun j : TileIndex [rows,64] => store16 (inputWord (address j)))
        (fun _ : TileIndex [64,cols] => store16 plus16) i)) = bf plus16 := by
  rw [ordered_dot_bf16]
  have zero : dotWords16 (fun j : TileIndex [rows,64] => store16 (inputWord (address j)))
      (fun _ : TileIndex [64,cols] => store16 plus16) i = zero32 := by
    unfold dotWords16
    apply foldl_fixed
    intro j _
    simp only [store16,entries.1]
    exact zero_input_product _
  rw [zero]
  change bf (FP.cast .bf16 .ieeeValue zero32) = _
  rw [entries.2.1]

def weightOffset (i : TileIndex [rows,cols]) : Nat := i.1.val*64+i.2.1.val

theorem weight_injective (fit : cols ≤ 64) :
    Function.Injective (weightOffset : TileIndex [rows,cols] → Nat) := by
  rintro ⟨ri,ci,⟨⟩⟩ ⟨rj,cj,⟨⟩⟩ same
  have hi := ci.isLt
  have hj := cj.isLt
  simp only [weightOffset] at same
  rw [show ri=rj from Fin.ext (by omega),show ci=cj from Fin.ext (by omega)]

theorem wordGradient16 (rest : Algebra Word) {m k n : Nat}
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (r : Fin m) (c : Fin n)
    (first : Nat)
    (one : ∀ j : Fin k, left (r,j,PUnit.unit) = store16 unit16)
    (row : ∀ j : Fin k, right (j,c,PUnit.unit) = store16 (rowInput (first+j.val))) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (FA4MLA.arithmetic (elementary rest))) .bf16 .bf16 [] left right (r,c,PUnit.unit))) =
      bf (FP.cast .bf16 .ieeeValue (dotRange first k zero32)) := by
  rw [ordered_dot_bf16]
  unfold dotWords16
  simp only [one, row, store16]
  change bf (FP.cast .bf16 .ieeeValue
     ((List.finRange k).foldl (fun a (j : Fin k) => FP.add .ieeeValue a
       (contribution (first+j.val))) zero32)) = _
  rw [dotRange_finRange]

theorem wordGradient32 (rest : Algebra Word) {m k n : Nat}
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n])
    (r : Fin m) (c : Fin n)
    (first : Nat)
    (one : ∀ j : Fin k, left (r,j,PUnit.unit) = store32 (FP.cast .fp32 .ieeeValue unit16))
    (row : ∀ j : Fin k, right (j,c,PUnit.unit) =
      store32 (FP.cast .fp32 .ieeeValue (rowInput (first+j.val)))) :
    Cell.mk .real ((model rest).cast none .fp32 .real
      (values (scalar (FA4MLA.arithmetic (elementary rest))) .fp32 .fp32 [] left right (r,c,PUnit.unit))) =
      f32 (dotRange first k zero32) := by
  rw [ordered_dot_fp32]
  unfold dotWords32
  simp only [one, row, store32]
  change f32 ((List.finRange k).foldl (fun a (j : Fin k) => FP.add .ieeeValue a
       (contribution (first+j.val))) zero32) = _
  rw [dotRange_finRange]

#axiomsClean zero_input_product
#axiomsClean zeroLogit
#axiomsClean weight_injective
#axiomsClean wordGradient16
#axiomsClean wordGradient32
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

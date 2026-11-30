import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PhaseDot

namespace VeriTile.Triton.FP.MLARotary.Prefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (phaseBase ordered_single_product)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming scalar -> graphScalar, values -> dotValues

noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
attribute [local irreducible] List.finRange TileShape.allIndices dotValues

private def dotAddress {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val * 128 + i.2.1.val

private theorem dot_address_injective (rows cols : Nat) (shape : cols ≤ 128) :
    Function.Injective (@dotAddress rows cols) := by
  rintro ⟨a,b,⟨⟩⟩ ⟨c,d,⟨⟩⟩ same
  have hb := b.isLt
  have hd := d.isLt
  change a.val * 128 + b.val = c.val * 128 + d.val at same
  have row : a = c := Fin.ext (by omega)
  have col : b = d := Fin.ext (by omega)
  cases row
  cases col
  rfl

private def dotLeft (rows : Nat) (s : State Word) : Values Word .real [rows,1] :=
  fun i => (s.mem "vmul" (i.1.val % 4)).read .real

private def dotRight (cols : Nat) (s : State Word) : Values Word .real [1,cols] :=
  fun i => (s.mem "vto_copy_4" (i.2.1.val % 128)).read .real

theorem dot_word_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (colsFit : cols ≤ 128) (i : Fin rows) (j : Fin cols) :
    (dotWork rest rows cols s).val.mem "vbmm" (i.val * 128 + j.val) =
      Cell.mk .real (store32 (FP.add .ieeeValue zero32
        (FP.mul .ieeeValue ((s.mem "vmul" (i.val % 4)).read .real).f32
          ((s.mem "vto_copy_4" (j.val % 128)).read .real).f32))) := by
  simp only [dotWork]
  refine (State.scatter_readback "vbmm" (@dotAddress rows cols) _ _
    (i,j,PUnit.unit) (dot_address_injective rows cols colsFit)).trans ?_
  change Cell.mk .real (dotValues (graphScalar (phaseBase rest)) .fp32 .fp32 []
    (dotLeft rows s) (dotRight cols s) (i,j,PUnit.unit)) = _
  rw [ordered_single_product rest rows cols (dotLeft rows s) (dotRight cols s) i j]
  rfl

theorem dot_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 4) (colsFit : cols ≤ 128) (r : RegionName) (i : Nat)
    (outside : r ≠ "vbmm" ∨ 512 ≤ i) :
    (dotWork rest rows cols s).val.mem r i = s.mem r i := by
  simp only [dotWork]
  apply State.scatter_frame
  rcases outside with region | offset
  · exact Or.inl region
  · refine Or.inr fun j _ => ?_
    have row := j.1.isLt
    have col := j.2.1.isLt
    change i ≠ j.1.val * 128 + j.2.1.val
    omega

#axiomsClean dot_word_at
#axiomsClean dot_frame

end
end VeriTile.Triton.FP.MLARotary.Prefix

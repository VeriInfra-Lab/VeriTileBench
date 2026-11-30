import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightFinishWord

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values)
open ReferenceWeightProjection (finish)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 2000000
attribute [local irreducible] List.finRange TileShape.allIndices values

private abbrev nan := bf (FP.Value.qNaN .bf16)

private def address {rows cols : Nat} (i : TileIndex [rows, cols]) :=
  i.1.val * 256 + i.2.1.val

private theorem address_injective (rows cols : Nat) (fit : cols ≤ 256) :
    Function.Injective (@address rows cols) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))


theorem at_zero (rest : Algebra Word) (s : State Word) (rows cols : Nat)
    (row : s.regs .nat [rows] "r73_row" = some (fun i => i.1.val))
    (col : s.regs .nat [cols] "r73_col" = some (fun i => i.1.val))
    (left : Values Word .bf16 [rows, 256]) (right : Values Word .bf16 [256, cols])
    (readLeft : s.regs .bf16 [rows, 256] "r73_left" = some left)
    (readRight : s.regs .bf16 [256, cols] "r73_right" = some right)
    (rowLive : 0 < rows) (colLive : 0 < cols) (fit : cols ≤ 256)
    (input : left (⟨0, rowLive⟩, ⟨0, by decide⟩, PUnit.unit) =
      VeriTile.Triton.FP.PermutePair.store16 (FP.Value.qNaN .bf16)) :
    (finish rest rows cols s row col left right readLeft readRight).val.mem "vmm_6" 0 = nan := by
  let i : TileIndex [rows, cols] := (⟨0, rowLive⟩, ⟨0, colLive⟩, PUnit.unit)
  change (finish rest rows cols s row col left right readLeft readRight).val.mem "vmm_6" (address i) = nan
  simp only [finish]
  erw [State.scatter_readback (shape := [rows, cols]) "vmm_6" address _ _ i
    (address_injective rows cols fit)]
  exact local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot.from_left rest left right i ⟨0, by decide⟩ input

#axiomsClean at_zero
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightFinishWord

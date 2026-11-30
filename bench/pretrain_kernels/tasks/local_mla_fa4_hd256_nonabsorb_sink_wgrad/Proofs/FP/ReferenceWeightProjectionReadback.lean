import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightFinishWord

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightProjectionReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values)
open ReferenceWeightProjection (Axes prepare axes_ready evaluate evaluate_val loaded loaded_row loaded_col loaded_left loaded_right)
open WeightProjectionInput (leftWords rightWords leftOffset)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 500000
attribute [local irreducible] List.finRange TileShape.allIndices values

private abbrev nan := bf (FP.Value.qNaN .bf16)

attribute [local irreducible] evaluate ReferenceWeightProjection.finish in
theorem word (M : Algebra Word) (s : State Word) (rows cols : Nat)
    (axes : Axes rows cols s) (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 256)
    (known : s.mem "vcat_5" 0 = nan) :
    (evaluate M rows cols s axes).val.mem "vmm_6" 0 = nan := by
  have first : leftWords rows s (⟨0, row⟩, ⟨0, by decide⟩, PUnit.unit) =
      VeriTile.Triton.FP.PermutePair.store16 (FP.Value.qNaN .bf16) := by
    change (s.mem "vcat_5" (leftOffset.evaluate 0)).read .bf16 = _
    have address : leftOffset.evaluate 0 = 0 := by decide +kernel
    rw [address, known, read_bf]
  have stateEq := evaluate_val M rows cols s axes
  have atCell := congrArg (fun (t : State Word) => t.mem "vmm_6" 0) stateEq
  exact atCell.trans (ReferenceWeightFinishWord.at_zero M _ rows cols (loaded_row axes) (loaded_col axes)
    (leftWords rows s) (rightWords cols s) (loaded_left rows cols s) (loaded_right rows cols s)
    row col fit first)

#axiomsClean word
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightProjectionReadback

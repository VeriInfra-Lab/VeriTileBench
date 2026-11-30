import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjectionReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightPreparedReading

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values)
open ReferenceWeightProjection (prepare prepare_mem axes_ready evaluate)

noncomputable section
set_option maxRecDepth 2500
set_option maxHeartbeats 500000
attribute [local irreducible] List.finRange TileShape.allIndices values

private abbrev nan := bf (FP.Value.qNaN .bf16)


def preparedState (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  let p := prepare rest rows cols s
  (evaluate rest rows cols p.val (axes_ready rest rows cols s)).val

attribute [local irreducible] prepare evaluate in
theorem word (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (row : 0 < rows) (col : 0 < cols) (fit : cols ≤ 256)
    (known : s.mem "vcat_5" 0 = nan) :
    (preparedState rest rows cols s).mem "vmm_6" 0 = nan := by
  have remains : (prepare rest rows cols s).val.mem "vcat_5" 0 = nan := by
    rw [prepare_mem rest rows cols s]
    exact known
  unfold preparedState
  exact ReferenceWeightProjectionReadback.word rest (prepare rest rows cols s).val rows cols
    (axes_ready rest rows cols s) row col fit remains

#axiomsClean word
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightPreparedReading

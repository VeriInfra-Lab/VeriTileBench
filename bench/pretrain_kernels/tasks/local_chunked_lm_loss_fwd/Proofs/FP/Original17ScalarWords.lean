import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original17
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observe_original17 (rest : Algebra Word) (s : State Word)
    (value : FP.Value .fp32) (source : s.mem "vsum_2" 0=f32 value) :
    (runOriginal17 rest 1 s).val.mem "out" 0=f32 value := by
  simp only [runOriginal17]
  refine (State.scatter_readback (shape:=[1]) "out" (fun _=>0) _ _
    ((0:Fin 1),PUnit.unit) (fun _ _ _=>Subsingleton.elim _ _)).trans ?_
  rw [source,read_f32]
  rfl

#axiomsClean observe_original17
end
end VeriTile.Triton.FP.ChunkedLM

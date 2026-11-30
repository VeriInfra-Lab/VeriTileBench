import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate47
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observe_candidate47 (rest : Algebra Word) (s : State Word)
    (left right : FP.Value .fp32)
    (lhs : s.mem "candidate_vadd_1" 0=f32 left) (rhs : s.mem "candidate_vsum_6" 0=f32 right) :
    (runCandidate47 rest 1 s).val.mem "candidate_vadd_2" 0=f32 (FP.add .ieeeValue left right) := by
  simp only [runCandidate47]
  refine (State.scatter_readback (shape:=[1]) "candidate_vadd_2" (fun _=>0) _ _
    ((0:Fin 1),PUnit.unit) (fun _ _ _=>Subsingleton.elim _ _)).trans ?_
  rw [lhs,rhs,read_f32]
  rfl

#axiomsClean observe_candidate47
end
end VeriTile.Triton.FP.ChunkedLM

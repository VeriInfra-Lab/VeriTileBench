import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate17
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observe_candidate17 (rest : Algebra Word) (s : State Word)
    (source : s.mem "candidate_vsum_2" 0=f32 chunk96) :
    (runCandidate17 rest 1 s).val.mem "candidate_vadd" 0=f32 chunk96 := by
  simp only [runCandidate17]
  first
  | rw [PointwiseScratch.dense_at 1 "candidate_vadd" _ _ 0 (by decide)]
  | refine (State.scatter_readback (shape:=[1]) "candidate_vadd" (fun _=>0) _ _
      ((0:Fin 1),PUnit.unit) (fun _ _ _=>Subsingleton.elim _ _)).trans ?_

  rw [source,read_f32]
  have zero : (model rest).literal (some .fp32) .real 0.0=store32 zero32 := by
    rw [show (0.0 : ℝ) = 0 by norm_num]
    exact FA4MLA.zero_literal (elementary rest) _
  erw [zero]
  change f32 (FP.add .ieeeValue zero32 chunk96)=_
  rw [show FP.add .ieeeValue zero32 chunk96=chunk96 by decide +kernel]

#axiomsClean observe_candidate17
end
end VeriTile.Triton.FP.ChunkedLM

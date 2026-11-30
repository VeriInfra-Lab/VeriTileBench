import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate3

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem upstreamCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    (runCandidate3 rest rows s).val.mem "candidate_vto_copy_5" 0 =
      Cell.mk .real ((model rest).cast (some .fp32) .bf16 .real ((s.mem "input1" 0).read .bf16)) := by
  simp only [runCandidate3]
  exact (State.scatter_readback (shape:=[1]) "candidate_vto_copy_5" (fun _ => 0) _ _
    ((0 : Fin 1),PUnit.unit) (by intro a b _; exact Subsingleton.elim a b)).trans rfl

#axiomsClean upstreamCandidate3
end
end VeriTile.Triton.FP.ChunkedLM.DX

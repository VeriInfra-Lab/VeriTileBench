import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate136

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

theorem copyScaledUpstream136 (rest : Algebra Word) (rows : Nat) (s : State Word) (value : Word)
    (canonical : s.mem "candidate_vto_copy_5" 0=Cell.mk .real ((model rest).cast (some .fp32) .bf16 .real value)) :
    (runCandidate136 rest rows s).val.mem "candidate_vmul_22" 0 =
      Cell.mk .real ((model rest).cast (some .fp32) .bf16 .real value) := by
  simp only [runCandidate136]
  refine (State.scatter_readback (shape:=[1]) "candidate_vmul_22" (fun _ => 0) _ _
    ((0 : Fin 1),PUnit.unit) (by intro a b _; exact Subsingleton.elim a b)).trans ?_
  dsimp only
  rw [canonical,Cell.read_same]
  change Cell.mk .real ((model rest).binary (some .fp32) .real .mul
    ((model rest).literal (some .fp32) .real 1.0)
    ((model rest).cast (some .fp32) .bf16 .real value)) = _
  rw [source_upstream]

#axiomsClean copyScaledUpstream136
end
end VeriTile.Triton.FP.ChunkedLM.DX

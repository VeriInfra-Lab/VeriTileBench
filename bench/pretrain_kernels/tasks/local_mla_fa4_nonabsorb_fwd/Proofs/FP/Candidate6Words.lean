import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate6

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 256) (source : MemoryAs s "candidate_vmul_4" 256 (fun i=> fp zero32)) :
    MemoryAs (runCandidate6 rest rows s).val "candidate_vadd_1" rows (fun i => fp one32) := by
  intro i atResult
  simp only [runCandidate6]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_1" _ _ i atResult]
  dsimp only
  rw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.2.1]
  change fp (FP.add .ieeeValue zero32 one32)=_
  rw [strict_zero.2.2.2.2.1]

#axiomsClean stageWordsCandidate6
end
end VeriTile.Triton.FP.NonAbsorbWideScore

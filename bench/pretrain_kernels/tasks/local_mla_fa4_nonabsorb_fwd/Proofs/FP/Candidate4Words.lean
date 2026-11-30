import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate4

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

theorem stageWordsCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 163840) (source : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i))) :
    MemoryAs (runCandidate4 rest rows s).val "candidate_vmul_3" rows (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) := by
  intro i atResult
  simp only [runCandidate4]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_3" _ _ i atResult]
  dsimp only
  have index : i/512%320*512+i%512=i := by
    have row : i/512 < 320 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).1]
  rfl

#axiomsClean stageWordsCandidate4
end
end VeriTile.Triton.FP.NonAbsorbWideScore

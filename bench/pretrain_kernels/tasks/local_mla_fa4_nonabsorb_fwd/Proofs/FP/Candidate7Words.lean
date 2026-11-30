import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate7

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

theorem stageWordsCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 524288) (source : MemoryAs s "parameter5" 524288 (fun i=> fp (keyHeads i))) :
    MemoryAs (runCandidate7 rest rows s).val "candidate_vmul_5" rows (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) := by
  intro i atResult
  simp only [runCandidate7]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_5" _ _ i atResult]
  dsimp only
  have index : i/256%2048*256+i%256=i := by
    have row : i/256 < 2048 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.2.2.1]
  rfl

#axiomsClean stageWordsCandidate7
end
end VeriTile.Triton.FP.NonAbsorbWideScore

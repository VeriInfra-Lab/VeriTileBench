import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate3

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

theorem stageWordsCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 393216) (source : MemoryAs s "parameter2" 393216 (fun i=> fp (queryHeads i))) :
    MemoryAs (runCandidate3 rest rows s).val "candidate_vmul_2" rows (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) := by
  intro i atResult
  simp only [runCandidate3]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_2" _ _ i atResult]
  dsimp only
  have index : i/256%1536*256+i%256=i := by
    have row : i/256 < 1536 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.2.2.1]
  rfl

#axiomsClean stageWordsCandidate3
end
end VeriTile.Triton.FP.NonAbsorbWideScore

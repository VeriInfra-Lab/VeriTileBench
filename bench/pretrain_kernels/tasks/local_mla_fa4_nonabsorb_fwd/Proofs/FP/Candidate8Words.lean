import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate8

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

theorem stageWordsCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 524288) (source : MemoryAs s "parameter6" 524288 (fun i=> fp zero32)) :
    MemoryAs (runCandidate8 rest rows s).val "candidate_vmul_6" rows (fun i => fp zero32) := by
  intro i atResult
  simp only [runCandidate8]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_6" _ _ i atResult]
  dsimp only
  have index : i/1024%512*1024+i%1024=i := by
    have row : i/1024 < 512 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  rw [(mapped_literals rest _).2.2.2.2.1]
  change fp (FP.mul .ieeeValue zero32 (FP.Value.ofBits .fp32 0x3d000000))=_
  rw [strict_zero.2.2.2.1]

#axiomsClean stageWordsCandidate8
end
end VeriTile.Triton.FP.NonAbsorbWideScore

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate15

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

theorem stageWordsCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 524288) (source : MemoryAs s "candidate_vmul_6" 524288 (fun i=> fp zero32)) :
    MemoryAs (runCandidate15 rest rows s).val "candidate_vto_copy_6" rows (fun i => bf plus16) := by
  intro i atResult
  simp only [runCandidate15]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_6" _ _ i atResult]
  dsimp only
  have index : i/1024%512*1024+i%1024=i := by
    have row : i/1024 < 512 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  change bf (FP.cast .bf16 .ieeeValue zero32)=_
  rw [strict_zero.2.2.2.2.2.2.1]

#axiomsClean stageWordsCandidate15
end
end VeriTile.Triton.FP.NonAbsorbWideScore

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate56
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ScoreArithmetic

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vbmm_2" 131072 (fun a=>fp scoreWord)) :
    MemoryAs (runCandidate56 rest rows s).val "candidate_vmul_20" rows (fun a=>fp scaledHDScore) := by
  intro i inside
  simp only [runCandidate56]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_20" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have index : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  rw [in0 _ index,read_fp,(mapped_literals (projectionRest rest) _).2.2.2.1]
  rfl

#axiomsClean stageWordsCandidate56
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ScoreArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate71

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate71 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤131072)
    (in0 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (in1 : MemoryAs s "candidate_vmul_21" 131072 (fun a=>fp scaledHDScore)) :
    MemoryAs (runCandidate71 rest rows s).val "candidate_vmasked_fill_3" rows (fun a=>fp (newCausalHDWord a)) := by
  intro i inside
  simp only [runCandidate71]
  rw [PointwiseScratch.dense_at rows "candidate_vmasked_fill_3" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have x : i/128%128*128+i%128<16384 := by omega
  have y : i/16384%8*16384+i/128%128*128+i%128<131072 := by omega
  simp only [in0 _ x,read_predicate,causal_wrap,in1 _ y,read_fp]
  unfold newCausalHDWord
  cases causalOff i <;> rfl

#axiomsClean stageWordsCandidate71
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores

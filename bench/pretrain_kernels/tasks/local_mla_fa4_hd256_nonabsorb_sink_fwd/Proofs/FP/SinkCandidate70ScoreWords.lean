import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate70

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

theorem stageWordsCandidate70 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤16384)
    (in0 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int))) :
    MemoryAs (runCandidate70 rest rows s).val "candidate_vgt_1" rows (fun a=>predicate (causalOff a)) := by
  intro i inside
  simp only [runCandidate70]
  rw [PointwiseScratch.dense_at rows "candidate_vgt_1" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have valid : i/128%128<128 := by omega
  simp only [in0 _ valid,read_signed]
  rfl

#axiomsClean stageWordsCandidate70
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate58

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

theorem stageWordsCandidate58 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤128)
    (in0 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128))) :
    MemoryAs (runCandidate58 rest rows s).val "candidate_vsub_2" rows (fun a=>signed (a : Int)) := by
  intro i inside
  simp only [runCandidate58]
  rw [PointwiseScratch.dense_at rows "candidate_vsub_2" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  rw [in0 _ (by omega),read_signed]
  change signed ((i : Int)+128-128)=_
  rw [Int.add_sub_cancel]

#axiomsClean stageWordsCandidate58
end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores

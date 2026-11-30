import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate9
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observe_candidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 96) (source : Filled s "candidate_vexp" 98304 (f32 one32)) :
    Filled (runCandidate9 rest rows s).val "candidate_vsum_1" rows (f32 vocabSize) := by
  intro i inside
  simp only [runCandidate9]
  rw [PointwiseScratch.dense_at rows "candidate_vsum_1" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  let row : Fin rows := ⟨i,inside⟩
  let values : Values Word .real [rows,1024] :=
    fun tile => (s.mem "candidate_vexp" (tile.1.val*1024+tile.2.1.val)).read .real
  have reads (lane : Fin 1024) : values (row,lane,PUnit.unit)=store32 one32 := by
    have bound := lane.isLt
    change (s.mem "candidate_vexp" (i*1024+lane.val)).read .real=_
    rw [source _ (by omega),read_f32]
  change Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).reduceSum (some .fp32) 1 Bool.false values (row,PUnit.unit)))=_
  rw [vocabulary_sum rest values row reads]
  rfl


#axiomsClean observe_candidate9
end
end VeriTile.Triton.FP.ChunkedLM

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate129
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.ChunkedLM (model bf f32 Entire Filled read_bf read_f32 read_signed read_pred vocabulary_sum vocabulary_max
  vocabSize signed pred entries scale_literal select_literal one_literal)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph (best)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observeCandidate129 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 32) (source : Filled s "candidate_vto_copy_18" 32768 (f32 zero32)) :
    Filled (runCandidate129 rest rows s).val "candidate_vmax_8_value" rows (f32 zero32) := by
  intro i inside
  simp only [runCandidate129]
  rw [PointwiseScratch.dense_at rows "candidate_vmax_8_value" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  let row : Fin rows := ⟨i,inside⟩
  let values : Values Word .real [rows,1024] :=
    fun tile => (s.mem "candidate_vto_copy_18" (tile.1.val*1024+tile.2.1.val%1024)).read .real
  have reads (lane : Fin 1024) : values (row,lane,PUnit.unit)=store32 zero32 := by
    have bound := lane.isLt
    change (s.mem "candidate_vto_copy_18" (i*1024+lane.val%1024)).read .real=_
    rw [Nat.mod_eq_of_lt bound,source _ (by omega),read_f32]
  change Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).reduceMax (some .fp32) 1 Bool.false values (row,PUnit.unit)))=_
  rw [vocabulary_max rest values row reads]
  rfl


#axiomsClean observeCandidate129
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

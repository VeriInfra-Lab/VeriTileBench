import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original6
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

theorem observeOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (source : Filled s "vto_copy_1" 327680 (f32 zero32)) :
    Filled (runOriginal6 rest rows s).val "vmax_1_index" rows (signed 0) := by
  intro i inside
  simp only [runOriginal6]
  rw [PointwiseScratch.dense_at rows "vmax_1_index" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have zero (lane : Fin 1024) :
      ((s.mem "vto_copy_1" (i*1024+lane.val)).read .real).f32=zero32 := by
    have b := lane.isLt
    rw [source _ (by omega),read_f32]
    rfl
  change signed (Int.ofNat (best (by decide : 0<1024) (fun lane =>
    ((s.mem "vto_copy_1" (i*1024+lane.val%1024)).read .real).f32)).val)=_
  have choose := first_of_zero_row (by decide : 0<1024) (fun lane =>
    ((s.mem "vto_copy_1" (i*1024+lane.val%1024)).read .real).f32) (fun lane => by
    simpa only [Nat.mod_eq_of_lt lane.isLt] using zero lane)
  rw [choose]
  rfl


#axiomsClean observeOriginal6
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original1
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

theorem observeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (selected : Entire s "parameter2" (f32 one32)) :
    Filled (runOriginal1 rest rows s).val "vgt" rows (pred Bool.true) := by
  intro i inside
  simp only [runOriginal1]
  rw [PointwiseScratch.dense_at rows "vgt" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [selected _,read_f32,select_literal]
  change pred (FP.lt .ieeeValue selectionWord one32)=_
  rw [entries.2.2.2.1]


#axiomsClean observeOriginal1
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

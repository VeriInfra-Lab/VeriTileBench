import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate1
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

theorem observe_candidate1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (selected : Entire s "parameter2" (f32 one32)) :
    Filled (runCandidate1 rest rows s).val "candidate_vgt" rows (pred Bool.true) := by
  intro i inside
  simp only [runCandidate1]
  rw [PointwiseScratch.dense_at rows "candidate_vgt" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [selected _,read_f32,select_literal]
  change pred (FP.lt .ieeeValue selectionWord one32)=_
  rw [entries.2.2.2.1]


#axiomsClean observe_candidate1
end
end VeriTile.Triton.FP.ChunkedLM

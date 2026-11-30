import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate0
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

theorem observe_candidate0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536) (weights : Entire s "parameter0" (bf plus16)) :
    Filled (runCandidate0 rest rows s).val "candidate_vmul" rows (bf plus16) := by
  intro i inside
  simp only [runCandidate0]
  rw [PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [weights _,read_bf,scale_literal]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue scaleWord))=_
  rw [entries.2.2.1]


#axiomsClean observe_candidate0
end
end VeriTile.Triton.FP.ChunkedLM

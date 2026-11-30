import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate142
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

theorem observeCandidate142 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 1) (upstream : s.mem "candidate_vto_copy_5" 0 = f32 vocabSize) :
    (runCandidate142 rest rows s).val.mem "candidate_vmul_22" 0 = f32 vocabSize := by
  simp only [runCandidate142]
  first
  | rw [PointwiseScratch.dense_at 1 "candidate_vmul_22" _ _ 0 (by decide)]
  | refine (State.scatter_readback (shape:=[1]) "candidate_vmul_22" (fun _ => 0) _ _
      ((0 : Fin 1),PUnit.unit) (by intro a b _; exact Subsingleton.elim a b)).trans ?_
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [upstream,read_f32,show (1.0 : ℝ)=1 by norm_num,one_literal]
  change f32 (FP.mul .ieeeValue one32 vocabSize)=_
  rw [gradient_arithmetic.1]


#axiomsClean observeCandidate142
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

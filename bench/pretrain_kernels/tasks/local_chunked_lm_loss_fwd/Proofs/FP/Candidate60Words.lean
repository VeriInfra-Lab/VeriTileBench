import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate60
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

theorem observe_candidate60 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 32) (source : Filled s "candidate_vneg_3" 32 (f32 logVocab)) (second : Filled s "candidate_vto_copy" 320 (f32 one32)) :
    Filled (runCandidate60 rest rows s).val "candidate_vmul_4" rows (f32 logVocab) := by
  intro i inside
  simp only [runCandidate60]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_4" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ok : (i+288) < 320 := by omega
  rw [source i (inside.trans_le fit),second (i+288) ok,read_f32]
  change f32 (FP.mul .ieeeValue logVocab one32)=_
  rw [entries.2.2.2.2.2.2.2]


#axiomsClean observe_candidate60
end
end VeriTile.Triton.FP.ChunkedLM

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate45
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

theorem observe_candidate45 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 96) (source : Filled s "candidate_vneg_2" 96 (f32 logVocab)) (second : Filled s "candidate_vto_copy" 320 (f32 one32)) :
    Filled (runCandidate45 rest rows s).val "candidate_vmul_3" rows (f32 logVocab) := by
  intro i inside
  simp only [runCandidate45]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_3" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ok : (i+192) < 320 := by omega
  rw [source i (inside.trans_le fit),second (i+192) ok,read_f32]
  change f32 (FP.mul .ieeeValue logVocab one32)=_
  rw [entries.2.2.2.2.2.2.2]


#axiomsClean observe_candidate45
end
end VeriTile.Triton.FP.ChunkedLM

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate41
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

theorem observe_candidate41 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 96) (source : Filled s "candidate_vto_copy_3" 98304 (f32 zero32)) (label : Entire s "parameter1" (signed 0)) :
    Filled (runCandidate41 rest rows s).val "candidate_vgather_2" rows (f32 zero32) := by
  intro i inside
  simp only [runCandidate41]
  rw [PointwiseScratch.dense_at rows "candidate_vgather_2" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [label _,read_signed]
  try simp only [Int.zero_emod,Int.zero_tmod,Nat.zero_add,Nat.add_zero,Int.ofNat_eq_coe,Int.reduceNeg,Int.reduceAdd,Int.toNat_natCast]
  have inRow : i*1024 < 98304 := by omega
  erw [source _ inRow]
  rfl


#axiomsClean observe_candidate41
end
end VeriTile.Triton.FP.ChunkedLM

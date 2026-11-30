import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate52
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

theorem observe_candidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 32768) (source : Filled s "candidate_vto_copy_4" 32768 (f32 zero32)) (peak : Filled s "candidate_vmax_4_value" 32 (f32 zero32)) :
    Filled (runCandidate52 rest rows s).val "candidate_vsub_9" rows (f32 zero32) := by
  intro i inside
  simp only [runCandidate52]
  rw [PointwiseScratch.dense_at rows "candidate_vsub_9" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%32)*1024+i%1024 < 32768 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 32 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  have group := Nat.mod_lt (i/1024) (show 0 < 32 by decide)
  rw [source _ ix,peak _ group,read_f32]
  change f32 (FP.sub .ieeeValue zero32 zero32)=_
  rw [entries.2.2.2.2.1]


#axiomsClean observe_candidate52
end
end VeriTile.Triton.FP.ChunkedLM

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate37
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

theorem observe_candidate37 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 98304) (source : Filled s "candidate_vto_copy_3" 98304 (f32 zero32)) (peak : Filled s "candidate_vmax_3_value" 96 (f32 zero32)) :
    Filled (runCandidate37 rest rows s).val "candidate_vsub_6" rows (f32 zero32) := by
  intro i inside
  simp only [runCandidate37]
  rw [PointwiseScratch.dense_at rows "candidate_vsub_6" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%96)*1024+i%1024 < 98304 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 96 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  have group := Nat.mod_lt (i/1024) (show 0 < 96 by decide)
  rw [source _ ix,peak _ group,read_f32]
  change f32 (FP.sub .ieeeValue zero32 zero32)=_
  rw [entries.2.2.2.2.1]


#axiomsClean observe_candidate37
end
end VeriTile.Triton.FP.ChunkedLM

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate49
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

theorem observe_candidate49 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 32768) (source : Filled s "candidate_vmm_3" 32768 (bf plus16)) :
    Filled (runCandidate49 rest rows s).val "candidate_vto_copy_4" rows (f32 zero32) := by
  intro i inside
  simp only [runCandidate49]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_4" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%32)*1024+i%1024 < 32768 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 32 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  rw [source _ ix,read_bf]
  change f32 (FP.cast .fp32 .ieeeValue plus16)=_
  rw [entries.1]


#axiomsClean observe_candidate49
end
end VeriTile.Triton.FP.ChunkedLM

import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate162
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.ChunkedLM (model bf f32 Entire Filled read_f32 read_signed signed)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observeCandidate162 (rest : Algebra Word) (width : Nat) (s : State Word)
    (fit : width≤32768) (source : AtClassOne s "candidate_vadd_26" 32 (f32 one32))
    (indices : Filled s "candidate_vmax_8_index" 32 (signed 0)) :
    AtClassOne (runCandidate162 rest width s).val "candidate_vscatter_7" (width/1024) (f32 one32) := by
  intro token tokenFit
  let i := token*1024+1
  have inside : i<width := by dsimp [i]; omega
  simp only [runCandidate162]
  rw [PointwiseScratch.dense_at width "candidate_vscatter_7" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have group : i/1024=token := by dsimp [i]; omega
  have lane : i%1024=1 := by dsimp [i]; omega
  have bounded : i/1024%32 < 32 := Nat.mod_lt _ (by decide)
  try rw [indices _ bounded, read_signed]
  simp only [group,lane,Nat.mod_eq_of_lt (show token<32 by omega),Nat.add_zero]
  try rw [indices _ bounded, read_signed]
  have signedLane : (i : Int) % 1024 = 1 := by dsimp [i]; omega
  try simp only [signedLane, Int.ofNat_eq_natCast, Nat.cast_one]
  try simp only [show (0:Int) ≠ 1 by decide,if_false,Bool.false_eq_true]
  try rw [source token (by omega),read_f32]
  rfl

#axiomsClean observeCandidate162
end
end VeriTile.Triton.FP.ChunkedLM.WGrad

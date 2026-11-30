import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate48

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate48 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 16384)
    (in0 : MemoryAs s "candidate_vsub_1" 8192 (fun a => bf plus16))
    (in1 : MemoryAs s "candidate_vadd_5" 8192 (fun a => bf plus16)) :
    MemoryAs (runCandidate48 rest rows s).val "candidate_vcat_1" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate48]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_1" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have lo : i/8192%2*4096+i/64%128*32+i%32<8192 := by omega
  have hi : i/8192%2*4096+i/64%128*32+(i%64-32)%32<8192 := by omega
  split
  · rw [in0 _ lo,read_bf]
    rfl
  · rw [in1 _ hi,read_bf]
    rfl

#axiomsClean stageWordsCandidate48
end
end VeriTile.Triton.FP.NonAbsorbWideScore

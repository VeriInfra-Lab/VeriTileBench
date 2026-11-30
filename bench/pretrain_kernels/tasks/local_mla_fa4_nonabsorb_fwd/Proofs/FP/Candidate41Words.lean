import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate41

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate41 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 131072)
    (in0 : MemoryAs s "candidate_vsub" 65536 (fun a => bf plus16))
    (in1 : MemoryAs s "candidate_vadd_4" 65536 (fun a => bf plus16)) :
    MemoryAs (runCandidate41 rest rows s).val "candidate_vcat" rows (fun _ => bf plus16) := by
  intro i inside
  simp only [runCandidate41]
  rw [PointwiseScratch.dense_at rows "candidate_vcat" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]

  have lo : i/65536%2*32768+i/8192%8*4096+i/64%128*32+i%32<65536 := by omega
  have hi : i/65536%2*32768+i/8192%8*4096+i/64%128*32+(i%64-32)%32<65536 := by omega
  split
  · rw [in0 _ lo,read_bf]
    rfl
  · rw [in1 _ hi,read_bf]
    rfl

#axiomsClean stageWordsCandidate41
end
end VeriTile.Triton.FP.NonAbsorbWideScore

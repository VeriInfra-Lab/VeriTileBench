import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate31

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsCandidate31 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 256)
    (in0 : MemoryAs s "candidate_vadd_3" 256 (fun a => fp square32)) :
    MemoryAs (runCandidate31 rest rows s).val "candidate_vrsqrt_1" rows (fun _ => fp inverse16) := by
  intro i inside
  simp only [runCandidate31]
  rw [PointwiseScratch.dense_at rows "candidate_vrsqrt_1" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/128%2*128+i%128<256 := by omega
  rw [in0 _ bound0,read_fp]
  rw [model_rsqrt]
  rfl

#axiomsClean stageWordsCandidate31
end
end VeriTile.Triton.FP.NonAbsorbWideScore

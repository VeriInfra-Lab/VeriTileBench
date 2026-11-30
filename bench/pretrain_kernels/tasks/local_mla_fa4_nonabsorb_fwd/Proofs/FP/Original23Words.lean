import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original23

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 256)
    (in0 : MemoryAs s "vadd_2" 256 (fun a => fp square32)) :
    MemoryAs (runOriginal23 rest rows s).val "vrsqrt" rows (fun _ => fp inverse16) := by
  intro i inside
  simp only [runOriginal23]
  rw [PointwiseScratch.dense_at rows "vrsqrt" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/128%2*128+i%128<256 := by omega
  rw [in0 _ bound0,read_fp]
  rw [model_rsqrt]
  rfl

#axiomsClean stageWordsOriginal23
end
end VeriTile.Triton.FP.NonAbsorbWideScore

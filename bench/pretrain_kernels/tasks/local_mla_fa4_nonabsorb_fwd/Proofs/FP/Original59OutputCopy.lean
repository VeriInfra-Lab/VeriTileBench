import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original59

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal59 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤262144) (input : MemoryAs s "vsoftmax" 262144 (fun _=>fp nan32)) :
    MemoryAs (runOriginal59 rest rows s).val "vto_copy_21" rows (fun _=>bf nan16) := by
  intro i inside
  simp only [runOriginal59]
  rw [PointwiseScratch.dense_at rows "vto_copy_21" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have offset : i/131072%2*131072+i/16384%8*16384+i/128%128*128+i%128<262144 := by omega
  rw [input _ offset,read_fp]
  rfl

#axiomsClean stageWordsOriginal59

end
end VeriTile.Triton.FP.NonAbsorbWideScore

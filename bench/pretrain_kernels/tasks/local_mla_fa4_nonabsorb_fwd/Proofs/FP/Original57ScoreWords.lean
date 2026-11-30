import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original57

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem stageWordsOriginal57 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤262144)
    (in0 : MemoryAs s "vadd_6" 262144 (fun a=>bf positiveInf16)) :
    MemoryAs (runOriginal57 rest rows s).val "vto_copy_20" rows (fun a=>fp positiveInfinity) := by
  intro i inside
  simp only [runOriginal57]
  rw [PointwiseScratch.dense_at rows "vto_copy_20" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have offset : i/131072%2*131072+i/16384%8*16384+i/128%128*128+i%128<262144 := by omega
  rw [in0 _ offset,read_bf]
  change fp (FP.cast .fp32 .ieeeValue positiveInf16)=_
  rw [inf_widen]

#axiomsClean stageWordsOriginal57
end
end VeriTile.Triton.FP.NonAbsorbWideScore

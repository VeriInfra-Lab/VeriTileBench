import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original16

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

theorem stageWordsOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤16384)
 :
    MemoryAs (runOriginal16 rest rows s).val "vtriu" rows (fun a=>predicate (causalOff a)) := by
  intro i inside
  simp only [runOriginal16]
  rw [PointwiseScratch.dense_at rows "vtriu" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change predicate (if ((i / 128) % 128 + 1 ≤ i % 128) then Bool.true else Bool.false)=_
  unfold causalOff
  by_cases off : (i / 128) % 128 + 1 ≤ i % 128
  · rw [if_pos off]
    have on : ((i/128%128 : Nat) : Int)<((i%128 : Nat) : Int) := by omega
    rw [decide_eq_true on]
  · rw [if_neg off]
    have on : ¬ (((i/128%128 : Nat) : Int)<((i%128 : Nat) : Int)) := by omega
    rw [decide_eq_false on]

#axiomsClean stageWordsOriginal16
end
end VeriTile.Triton.FP.NonAbsorbWideScore

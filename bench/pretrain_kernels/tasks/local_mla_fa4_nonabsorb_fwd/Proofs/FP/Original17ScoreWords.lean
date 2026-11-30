import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original17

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

theorem stageWordsOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤32768)
    (in0 : MemoryAs s "vtriu" 16384 (fun a=>predicate (causalOff a))) :
    MemoryAs (runOriginal17 rest rows s).val "vmasked_fill" rows (fun a=>bf (oldCausalWord a)) := by
  intro i inside
  simp only [runOriginal17]
  rw [PointwiseScratch.dense_at rows "vmasked_fill" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have masked : i/128%128*128+i%128<16384 := by omega
  simp only [in0 _ masked,read_predicate,causal_wrap]
  rw [(mapped_literals rest _).2.2.2.2.2.2.2.2.1,(mapped_literals rest _).2.2.2.2.2.2.2.2.2]
  unfold oldCausalWord
  cases causalOff i
  · have narrow : (model rest).cast none .real .bf16 (store32 zero32)=store16 plus16 :=
      (FA4MLA.narrow32 (elementary rest) none zero32).trans (congrArg store16 strict_zero.2.2.2.2.2.2.1)
    simp only [Bool.false_eq_true,if_false,narrow]
    rfl
  · rfl

#axiomsClean stageWordsOriginal17
end
end VeriTile.Triton.FP.NonAbsorbWideScore

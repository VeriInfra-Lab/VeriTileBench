import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep35
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalizationStep36
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.NormalizationReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (region)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000
attribute [local irreducible] List.finRange TileShape.allIndices

/-- The changed key gain is carried through the original multiplication and cast. -/
theorem witness_gain :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue queryWord) one32) = queryWord := by
  decide +kernel

#axiomsClean witness_gain


theorem scale_key (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word) (gain : FP.Value .bf16)
    (fit : rows ≤ 131072)
    (in0 : MemoryAs s (region scratch "vto_copy_4") 512 (fun _ => bf gain))
    (in1 : MemoryAs s (region scratch "vmul_9") 131072 (fun a => fp one32)) :
    MemoryAs (KeyNormalizationStep35.evaluate scratch stem rest rows s).val (region scratch "vmul_10") rows (fun _ => fp (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue gain) one32)) := by
  intro i inside
  simp only [KeyNormalizationStep35.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmul_10") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i%512<512 := by omega
  erw [in0 _ bound0,read_bf]
  have bound1 : i/65536%2*65536+i/512%128*512+i%512<131072 := by omega
  erw [in1 _ bound1,read_fp]
  have widened : (model rest).cast (some .fp32) .bf16 .real (store16 gain) =
      store32 (FP.cast .fp32 .ieeeValue gain) := rfl
  rw [widened]
  rfl

#axiomsClean scale_key

theorem cast_key (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word) (gain : FP.Value .fp32)
    (fit : rows ≤ 131072)
    (in0 : MemoryAs s (region scratch "vmul_10") 131072 (fun _ => fp gain)) :
    MemoryAs (KeyNormalizationStep36.evaluate scratch stem rest rows s).val (region scratch "vto_copy_19") rows (fun _ => bf (FP.cast .bf16 .ieeeValue gain)) := by
  intro i inside
  simp only [KeyNormalizationStep36.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vto_copy_19") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have bound0 : i/65536%2*65536+i/512%128*512+i%512<131072 := by omega
  erw [in0 _ bound0,read_fp]
  rfl

#axiomsClean cast_key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.NormalizationReadback

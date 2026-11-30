import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.SignedRotaryProduct
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateSecondWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotaryPacked
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.RotaryReads
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open SignedRotaryProduct (Wide)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 5800000

theorem firstQuery (M : Algebra Word) (s : State Word) (input : ZeroMemory s "candidate_vadd_4" 131072) :
    Wide (CandidateRotationCode.QueryPack.evaluate M 65536 s).val "candidate_vto_copy_28" 65536 := by
  intro i inside
  obtain ⟨sign, word⟩ := input (i / 64 % 128 * 1024 + i / 8192 % 8 * 64 + i % 64) (by omega)
  refine ⟨sign, ?_⟩
  simp only [CandidateRotationCode.QueryPack.evaluate]
  rw [dense_at 65536 "candidate_vto_copy_28" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [word, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign)) = fp (FP.Value.zero .fp32 sign)
  exact congrArg fp (by cases sign <;> decide +kernel)
#axiomsClean firstQuery

theorem firstKey (M : Algebra Word) (s : State Word) (input : ZeroMemory s "candidate_vadd_5" 16384) :
    Wide (CandidateRotationCode.KeyPack.evaluate M 8192 s).val "candidate_vto_copy_29" 8192 := by
  intro i inside
  obtain ⟨sign, word⟩ := input (i / 64 % 128 * 128 + i % 64) (by omega)
  refine ⟨sign, ?_⟩
  simp only [CandidateRotationCode.KeyPack.evaluate]
  rw [dense_at 8192 "candidate_vto_copy_29" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [word, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign)) = fp (FP.Value.zero .fp32 sign)
  exact congrArg fp (by cases sign <;> decide +kernel)
#axiomsClean firstKey

theorem secondQuery (M : Algebra Word) (s : State Word) (input : ZeroMemory s "candidate_vadd_4" 131072) :
    Wide (CandidateSecondWiden.Query.evaluate M 65536 s).val "candidate_vto_copy_33" 65536 := by
  intro i inside
  obtain ⟨sign, word⟩ := input (i / 64 % 128 * 1024 + i / 8192 % 8 * 64 + i % 64 + 512) (by omega)
  refine ⟨sign, ?_⟩
  simp only [CandidateSecondWiden.Query.evaluate]
  rw [dense_at 65536 "candidate_vto_copy_33" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [word, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign)) = fp (FP.Value.zero .fp32 sign)
  exact congrArg fp (by cases sign <;> decide +kernel)
#axiomsClean secondQuery

theorem secondKey (M : Algebra Word) (s : State Word) (input : ZeroMemory s "candidate_vadd_5" 16384) :
    Wide (CandidateSecondWiden.Key.evaluate M 8192 s).val "candidate_vto_copy_34" 8192 := by
  intro i inside
  obtain ⟨sign, word⟩ := input (i / 64 % 128 * 128 + i % 64 + 64) (by omega)
  refine ⟨sign, ?_⟩
  simp only [CandidateSecondWiden.Key.evaluate]
  rw [dense_at 8192 "candidate_vto_copy_34" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [word, read_bf]
  change fp (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign)) = fp (FP.Value.zero .fp32 sign)
  exact congrArg fp (by cases sign <;> decide +kernel)
#axiomsClean secondKey
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.RotaryReads

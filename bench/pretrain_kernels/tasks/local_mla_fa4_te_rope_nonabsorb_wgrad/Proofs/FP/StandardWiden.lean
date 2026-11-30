import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardPack
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate53
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate54
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate64
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate65

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardWiden

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_varlen_dx.WideScoreWords (headWord)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open StandardPack (Head16 Head32)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem cast_zero (M : Algebra Word) (p : Option ComputeDType) (sign : Bool) :
    Cell.mk .real ((model M).cast p .bf16 .real (store16 (FP.Value.zero .bf16 sign))) =
      fp (FP.Value.zero .fp32 sign) := by
  change fp (FP.cast .fp32 .ieeeValue (FP.Value.zero .bf16 sign)) = fp (FP.Value.zero .fp32 sign)
  exact congrArg fp (by cases sign <;> decide +kernel)

private theorem read_53 (M : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 196608)
    (input : Head16 s "candidate_vcat_2" 393216 Bool.true) :
    Head32 (runCandidate53 M rows s).val "candidate_vto_copy_20" rows Bool.true := by
  intro i inside
  have live := inside.trans_le fit
  simp only [runCandidate53]
  rw [dense_at rows "candidate_vto_copy_20" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  have address : i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192 < 393216 := by omega
  have lane : (i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192) % 192 = i % 192 := by omega
  have word := input _ address
  rw [lane] at word
  by_cases head : i % 192 = 0
  · rw [if_pos head] at word ⊢
    rw [word, read_bf]
    rfl
  · rw [if_neg head] at word ⊢
    obtain ⟨sign, zero⟩ := word
    rw [zero, read_bf]
    exact ⟨sign, cast_zero M _ sign⟩

theorem stage_53 (M : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : Head16 s "candidate_vcat_2" 393216 Bool.true)
    (readFit : 393216 ≤ b "candidate_vcat_2") (outFit : 196608 ≤ b "candidate_vto_copy_20") :
    ∃ t, Trace (model M) b candidate53.surfaceBody s t ∧
      Head32 t "candidate_vto_copy_20" 196608 Bool.true := by
  let t := runCandidate53 M 196608 s
  have ran : Trace (model M) b (widthCandidate53 196608).surfaceBody s t.val :=
    ⟨t.property, safeCandidate53 M 196608 s b readFit (by decide) outFit⟩
  exact ⟨t.val, pin ran (congrArg ComputeKernel.surfaceBody widthCandidate53_exact),
    read_53 M 196608 s (by decide) input⟩

#axiomsClean stage_53

private theorem read_54 (M : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 196608)
    (input : Head16 s "candidate_vcat_3" 393216 Bool.false) :
    Head32 (runCandidate54 M rows s).val "candidate_vto_copy_21" rows Bool.false := by
  intro i inside
  have live := inside.trans_le fit
  simp only [runCandidate54]
  rw [dense_at rows "candidate_vto_copy_21" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  have address : i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192 < 393216 := by omega
  have lane : (i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192) % 192 = i % 192 := by omega
  have word := input _ address
  rw [lane] at word
  by_cases head : i % 192 = 0
  · rw [if_pos head] at word ⊢
    rw [word, read_bf]
    rfl
  · rw [if_neg head] at word ⊢
    obtain ⟨sign, zero⟩ := word
    rw [zero, read_bf]
    exact ⟨sign, cast_zero M _ sign⟩

theorem stage_54 (M : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : Head16 s "candidate_vcat_3" 393216 Bool.false)
    (readFit : 393216 ≤ b "candidate_vcat_3") (outFit : 196608 ≤ b "candidate_vto_copy_21") :
    ∃ t, Trace (model M) b candidate54.surfaceBody s t ∧
      Head32 t "candidate_vto_copy_21" 196608 Bool.false := by
  let t := runCandidate54 M 196608 s
  have ran : Trace (model M) b (widthCandidate54 196608).surfaceBody s t.val :=
    ⟨t.property, safeCandidate54 M 196608 s b readFit (by decide) outFit⟩
  exact ⟨t.val, pin ran (congrArg ComputeKernel.surfaceBody widthCandidate54_exact),
    read_54 M 196608 s (by decide) input⟩

#axiomsClean stage_54

private theorem read_64 (M : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 196608)
    (input : Head16 s "candidate_vcat_2" 393216 Bool.true) :
    Head32 (runCandidate64 M rows s).val "candidate_vto_copy_23" rows Bool.true := by
  intro i inside
  have live := inside.trans_le fit
  simp only [runCandidate64]
  rw [dense_at rows "candidate_vto_copy_23" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  have address : i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192 + 196608 < 393216 := by omega
  have lane : (i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192 + 196608) % 192 = i % 192 := by omega
  have word := input _ address
  rw [lane] at word
  by_cases head : i % 192 = 0
  · rw [if_pos head] at word ⊢
    rw [word, read_bf]
    rfl
  · rw [if_neg head] at word ⊢
    obtain ⟨sign, zero⟩ := word
    rw [zero, read_bf]
    exact ⟨sign, cast_zero M _ sign⟩

theorem stage_64 (M : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : Head16 s "candidate_vcat_2" 393216 Bool.true)
    (readFit : 393216 ≤ b "candidate_vcat_2") (outFit : 196608 ≤ b "candidate_vto_copy_23") :
    ∃ t, Trace (model M) b candidate64.surfaceBody s t ∧
      Head32 t "candidate_vto_copy_23" 196608 Bool.true := by
  let t := runCandidate64 M 196608 s
  have ran : Trace (model M) b (widthCandidate64 196608).surfaceBody s t.val :=
    ⟨t.property, safeCandidate64 M 196608 s b readFit (by decide) outFit⟩
  exact ⟨t.val, pin ran (congrArg ComputeKernel.surfaceBody widthCandidate64_exact),
    read_64 M 196608 s (by decide) input⟩

#axiomsClean stage_64

private theorem read_65 (M : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 196608)
    (input : Head16 s "candidate_vcat_3" 393216 Bool.false) :
    Head32 (runCandidate65 M rows s).val "candidate_vto_copy_24" rows Bool.false := by
  intro i inside
  have live := inside.trans_le fit
  simp only [runCandidate65]
  rw [dense_at rows "candidate_vto_copy_24" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  have address : i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192 + 196608 < 393216 := by omega
  have lane : (i / 192 % 128 * 1536 + i / 24576 % 8 * 192 + i % 192 + 196608) % 192 = i % 192 := by omega
  have word := input _ address
  rw [lane] at word
  by_cases head : i % 192 = 0
  · rw [if_pos head] at word ⊢
    rw [word, read_bf]
    rfl
  · rw [if_neg head] at word ⊢
    obtain ⟨sign, zero⟩ := word
    rw [zero, read_bf]
    exact ⟨sign, cast_zero M _ sign⟩

theorem stage_65 (M : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : Head16 s "candidate_vcat_3" 393216 Bool.false)
    (readFit : 393216 ≤ b "candidate_vcat_3") (outFit : 196608 ≤ b "candidate_vto_copy_24") :
    ∃ t, Trace (model M) b candidate65.surfaceBody s t ∧
      Head32 t "candidate_vto_copy_24" 196608 Bool.false := by
  let t := runCandidate65 M 196608 s
  have ran : Trace (model M) b (widthCandidate65 196608).surfaceBody s t.val :=
    ⟨t.property, safeCandidate65 M 196608 s b readFit (by decide) outFit⟩
  exact ⟨t.val, pin ran (congrArg ComputeKernel.surfaceBody widthCandidate65_exact),
    read_65 M 196608 s (by decide) input⟩

#axiomsClean stage_65

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardWiden

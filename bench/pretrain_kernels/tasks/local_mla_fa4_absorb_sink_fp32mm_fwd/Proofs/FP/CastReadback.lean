import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.HeadRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.CastReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 minus16 minus64 store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp read_bf canonical_fp32_load)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)

theorem widen_keys (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 524288)
    (keys : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
      bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    MemoryAs (Casts.WidenKeys.evaluate (primitive rest) rows s).val "candidate_vto_copy_34" rows
      (fun _ => fp zero32) := by
  intro i inside
  let address := i / 65536 % 8 * 131072 + i / 512 % 128 * 512 + i % 512 + 65536
  have capacity : address < 1048576 := by dsimp only [address]; omega
  have offHalf : address / 512 % 256 ≠ 0 := by dsimp only [address]; omega
  simp only [Casts.WidenKeys.evaluate]
  rw [dense_at rows "candidate_vto_copy_34" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [keys address capacity]
  simp only [offHalf, false_and, if_false, read_bf]
  change fp (FP.cast .fp32 .ieeeValue plus16) = fp zero32
  exact congrArg fp (by decide +kernel)

theorem narrow_heads (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 1024 ≤ rows)
    (heads : HeadRun.FirstRows s) :
    MemoryAs (Casts.NarrowHeads.evaluate (primitive rest) rows s).val "candidate_vto_copy_35" 1024
      (fun _ => bf plus16) := by
  intro i inside
  let h : Fin 8 := ⟨i / 128 % 8, Nat.mod_lt _ (by decide)⟩
  let l : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩
  have address : i / 128 % 8 * 32768 + i / 1024 % 256 * 128 + i % 128 = h.val * 32768 + l.val := by
    dsimp only [h,l]
    omega
  simp only [Casts.NarrowHeads.evaluate]
  rw [dense_at rows "candidate_vto_copy_35" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, heads h l, read_fp]
  change Cell.mk .bf16
    (if (0 : BitVec 64) = minus64 then store16 minus16
      else store16 (FP.cast .bf16 .ieeeValue zero32)) = bf plus16
  rw [if_neg (show (0 : BitVec 64) ≠ minus64 by decide +kernel)]
  exact congrArg bf (by decide +kernel)

#axiomsClean widen_keys
#axiomsClean narrow_heads

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.CastReadback

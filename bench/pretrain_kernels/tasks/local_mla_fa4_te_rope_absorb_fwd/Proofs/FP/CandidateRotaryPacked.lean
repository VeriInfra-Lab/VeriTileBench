import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotaryPacked

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open CandidateRotationCode

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

def QueryOrigin (s : State Word) : Prop :=
  ∀ (head : Fin 8) (lane : Fin 64),
    s.mem "candidate_vto_copy_28" (head.val * 8192 + lane.val) = fp zero32

theorem query (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 65536 ≤ rows)
    (input : MemoryAs s "candidate_vadd_4" 1024 (fun _ => bf plus16)) :
    QueryOrigin (QueryPack.evaluate M rows s).val := by
  intro g lane
  let i := g.val * 8192 + lane.val
  have groupFit := g.isLt
  have laneFit := lane.isLt
  have inside : i < rows := by
    dsimp [i]
    omega
  have src : i / 64 % 128 * 1024 + i / 8192 % 8 * 64 + i % 64 =
      g.val * 64 + lane.val := by
    dsimp [i]
    omega
  change (QueryPack.evaluate M rows s).val.mem "candidate_vto_copy_28" i = fp zero32
  simp only [QueryPack.evaluate]
  rw [dense_at rows "candidate_vto_copy_28" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [src, input _ (by omega), read_bf]
  change fp (FP.cast .fp32 .ieeeValue plus16) = fp zero32
  exact congrArg fp zero_ones.2.2.2.2.2.1

theorem key (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (input : MemoryAs s "candidate_vadd_5" 128 (fun _ => bf plus16)) :
    MemoryAs (KeyPack.evaluate M rows s).val "candidate_vto_copy_29" 64 (fun _ => fp zero32) := by
  intro i inside
  have src : i / 64 % 128 * 128 + i % 64 = i := by omega
  simp only [KeyPack.evaluate]
  rw [dense_at rows "candidate_vto_copy_29" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [src, input i (by omega), read_bf]
  change fp (FP.cast .fp32 .ieeeValue plus16) = fp zero32
  exact congrArg fp zero_ones.2.2.2.2.2.1

#axiomsClean query
#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotaryPacked

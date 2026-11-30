import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceQueryRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.QueryHeadWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd
open CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem zero : ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩



def HeadZeros (s : State Word) (r : RegionName) (stride lanes : Nat) : Prop :=
  ∀ (head : Fin 8) (lane : Fin lanes), ∃ sign : Bool, s.mem r (head.val * stride + lane.val) = bf (FP.Value.zero .bf16 sign)

namespace Query

open ReferenceQueryRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    HeadZeros (evaluate M rows .evenDirect s).val "vmul_17" 4096 32 := by
  intro g j
  let i := g.val * 4096 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have inside : i < 32768 := by
    dsimp [i]
    omega
  have row : i / 32 % 128 = 0 := by
    dsimp [i]
    omega
  have head : i / 4096 % 8 = g.val := by
    dsimp [i]
    omega
  have inactive : ¬ ((g.val * 192 + i % 32 * 2 + 128) % 192 = 0) := by
    dsimp [i]
    omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  change ∃ sign : Bool, (evaluate M rows .evenDirect s).val.mem "vmul_17" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_17" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    HeadZeros (evaluate M rows .oddCross s).val "vmul_18" 4096 32 := by
  intro g j
  let i := g.val * 4096 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have inside : i < 32768 := by
    dsimp [i]
    omega
  have row : i / 32 % 128 = 0 := by
    dsimp [i]
    omega
  have head : i / 4096 % 8 = g.val := by
    dsimp [i]
    omega
  have inactive : ¬ ((g.val * 192 + i % 32 * 2 + 129) % 192 = 0) := by
    dsimp [i]
    omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  change ∃ sign : Bool, (evaluate M rows .oddCross s).val.mem "vmul_18" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_18" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    HeadZeros (evaluate M rows .oddDirect s).val "vmul_19" 4096 32 := by
  intro g j
  let i := g.val * 4096 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have inside : i < 32768 := by
    dsimp [i]
    omega
  have row : i / 32 % 128 = 0 := by
    dsimp [i]
    omega
  have head : i / 4096 % 8 = g.val := by
    dsimp [i]
    omega
  have inactive : ¬ ((g.val * 192 + i % 32 * 2 + 129) % 192 = 0) := by
    dsimp [i]
    omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  change ∃ sign : Bool, (evaluate M rows .oddDirect s).val.mem "vmul_19" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_19" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    HeadZeros (evaluate M rows .evenCross s).val "vmul_20" 4096 32 := by
  intro g j
  let i := g.val * 4096 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have inside : i < 32768 := by
    dsimp [i]
    omega
  have row : i / 32 % 128 = 0 := by
    dsimp [i]
    omega
  have head : i / 4096 % 8 = g.val := by
    dsimp [i]
    omega
  have inactive : ¬ ((g.val * 192 + i % 32 * 2 + 128) % 192 = 0) := by
    dsimp [i]
    omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  change ∃ sign : Bool, (evaluate M rows .evenCross s).val.mem "vmul_20" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_20" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (left : HeadZeros s "vmul_17" 4096 32) (right : HeadZeros s "vmul_18" 4096 32) :
    HeadZeros (evaluate M rows .even s).val "vsub_4" 4096 32 := by
  intro g j
  let i := g.val * 4096 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have inside : i < 32768 := by
    dsimp [i]
    omega
  have address : i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by
    dsimp [i]
    omega
  obtain ⟨ls, lword⟩ := left g j
  obtain ⟨rs, rword⟩ := right g j
  change ∃ sign : Bool, (evaluate M rows .even s).val.mem "vsub_4" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vsub_4" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := ZeroWords.subtract ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean even

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (left : HeadZeros s "vmul_19" 4096 32) (right : HeadZeros s "vmul_20" 4096 32) :
    HeadZeros (evaluate M rows .odd s).val "vadd_5" 4096 32 := by
  intro g j
  let i := g.val * 4096 + j.val
  have hg := g.isLt
  have hj := j.isLt
  have inside : i < 32768 := by
    dsimp [i]
    omega
  have address : i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by
    dsimp [i]
    omega
  obtain ⟨ls, lword⟩ := left g j
  obtain ⟨rs, rword⟩ := right g j
  change ∃ sign : Bool, (evaluate M rows .odd s).val.mem "vadd_5" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vadd_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := ZeroWords.add ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 65536 ≤ rows)
    (even : HeadZeros s "vsub_4" 4096 32) (odd : HeadZeros s "vadd_5" 4096 32) :
    HeadZeros (evaluate M rows .pack s).val "vcat_5" 8192 64 := by
  intro g j
  let i := g.val * 8192 + j.val
  let k : Fin 32 := ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩
  have hg := g.isLt
  have hj := j.isLt
  have inside : i < 65536 := by
    dsimp [i]
    omega
  have low : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + i % 32 = g.val * 4096 + k.val := by
    dsimp [i, k]
    omega
  change ∃ sign : Bool, (evaluate M rows .pack s).val.mem "vcat_5" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vcat_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  split
  · obtain ⟨sign, word⟩ := even g k
    rw [low, word, read_bf]
    exact ⟨sign, rfl⟩
  · rename_i upper
    have high : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + (i % 64 - 32) % 32 =
        g.val * 4096 + k.val := by
      have lane : 32 ≤ i % 64 := by simpa using upper
      dsimp [i, k] at lane ⊢
      omega
    obtain ⟨sign, word⟩ := odd g k
    rw [high, word, read_bf]
    exact ⟨sign, rfl⟩

#axiomsClean pack

end Query

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.QueryHeadWords

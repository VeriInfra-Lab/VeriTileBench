import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalConcatCode
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalConcatWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
open OriginalConcatCode

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

private theorem projected_address (i head stride batch : Nat)
    (inside : i < 192) (smallStride : 192 ≤ stride) (smallBatch : 192 ≤ batch) :
    let plane := i / 196608 % 2 * batch + i / 192 % 128 * stride +
      i / 24576 % 8 * head + (i % 192 - 0)
    plane / batch % 2 * batch + plane / stride % 128 * stride + plane % stride = i := by
  have batchDiv : i / 196608 = 0 := Nat.div_eq_of_lt (by omega)
  have rowDiv : i / 192 = 0 := Nat.div_eq_of_lt inside
  have headDiv : i / 24576 = 0 := Nat.div_eq_of_lt (by omega)
  have strideFits := inside.trans_le smallStride
  have batchFits := inside.trans_le smallBatch
  simp only [batchDiv, rowDiv, headDiv, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.sub_zero,
    Nat.mod_eq_of_lt inside, Nat.div_eq_of_lt batchFits, Nat.div_eq_of_lt strideFits,
    Nat.mod_eq_of_lt strideFits]

theorem query (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 192 ≤ rows)
    (head : MemoryAs s "vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (rotary : MemoryAs s "vcat_2" 64 (fun _ => bf plus16)) :
    MemoryAs (Query.evaluate M rows s).val "vcat_4" 192
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) := by
  intro i inside
  rw [Query.readback M rows s i (inside.trans_le fits)]
  change Cell.mk .bf16 (if i % 192 < 128
    then (s.mem "vmm_1" ((ConcatIndex.headOffset 196608 1536 192).atLane i)).read .bf16
    else (s.mem "vcat_2" (ConcatIndex.queryRotary.atLane i)).read .bf16) =
    bf (headLane Bool.true (decide (i % 192 = 0)))
  have selectedHead : (ConcatIndex.headOffset 196608 1536 192).atLane i = i :=
    projected_address i 192 1536 196608 inside (by decide) (by decide)
  have rotaryIndex : ConcatIndex.queryRotary.atLane i < 64 := by
    change i / 196608 % 2 * 65536 + i / 24576 % 8 * 8192 + i / 192 % 128 * 64 + (i % 192 - 128) % 64 < 64
    omega
  split
  · rw [selectedHead, head i (by omega), read_bf]
    rfl
  · rename_i inactive
    rw [rotary _ rotaryIndex, read_bf, decide_eq_false (by omega : ¬ (i % 192 = 0))]
    rfl

theorem key (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 192 ≤ rows)
    (head : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (rotary : MemoryAs s "vcat_3" 64 (fun _ => bf plus16)) :
    MemoryAs (Key.evaluate M rows s).val "vcat_5" 192
      (fun i => bf (headLane Bool.false (decide (i % 192 = 0)))) := by
  intro i inside
  rw [Key.readback M rows s i (inside.trans_le fits)]
  change Cell.mk .bf16 (if i % 192 < 128
    then (s.mem "vmm_3" ((ConcatIndex.headOffset 262144 2048 256).atLane i)).read .bf16
    else (s.mem "vcat_3" (ConcatIndex.keyRotary.atLane i)).read .bf16) =
    bf (headLane Bool.false (decide (i % 192 = 0)))
  have selectedHead : (ConcatIndex.headOffset 262144 2048 256).atLane i = i :=
    projected_address i 256 2048 262144 inside (by decide) (by decide)
  have rotaryIndex : ConcatIndex.keyRotary.atLane i < 64 := by
    change i / 196608 % 2 * 8192 + i / 192 % 128 * 64 + (i % 192 - 128) % 64 < 64
    omega
  split
  · rw [selectedHead, head i (by omega), read_bf]
    rw [Nat.mod_eq_of_lt (by omega : i < 256), Nat.mod_eq_of_lt inside]
    rfl
  · rename_i inactive
    rw [rotary _ rotaryIndex, read_bf, decide_eq_false (by omega : ¬ (i % 192 = 0))]
    rfl

#axiomsClean query
#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalConcatWords

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleTrig
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngles

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FiniteAngleTable

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_varlen_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (primitive cosine_read sine_read cosine_word_finite sine_word_finite)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private def angleIndex (i : Nat) : Nat :=
  i / 64 % 128 * 32 + (if i % 64 < 32 then i % 32 else (i % 64 - 32) % 32)

def word (i : Nat) : FP.Value .fp32 := FiniteAngles.word (angleIndex i)

theorem finite (i : Nat) : ∃ q, (word i).toRat? = some q :=
  FiniteAngles.word_finite (angleIndex i)

theorem table (rest : Algebra Word) (s : State Word)
    (input output : RegionName)
    (angles : MemoryAs s input 4096 (fun i => fp (FiniteAngles.word i))) :
    MemoryAs (AngleTable.evaluate (primitive rest) 8192 input output s).val output 8192
      (fun i => fp (word i)) := by
  intro i inside
  simp only [AngleTable.evaluate]
  rw [dense_at 8192 output _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, Nat.sub_zero]
  by_cases lower : i % 64 < 32
  · simp only [lower, decide_true, if_true, word, angleIndex, if_pos lower]
    rw [angles _ (by omega), read_fp]
    rfl
  · simp only [lower, decide_false, Bool.false_eq_true, if_false, word, angleIndex, if_neg lower]
    rw [angles _ (by omega), read_fp]
    rfl

theorem trig (rest : Algebra Word) (s : State Word)
    (input output : RegionName) (sine : Bool)
    (angles : MemoryAs s input 8192 (fun i => fp (word i))) :
    MemoryAs (AngleTrig.evaluate (primitive rest) 8192 input output sine s).val output 8192
      (fun i => fp (AngleTrig.word sine (word i))) := by
  intro i inside
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  cases sine <;>
    (simp only [AngleTrig.evaluate, AngleTrig.word]
     rw [dense_at 8192 _ _ _ i inside]
     simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
       Fin.val_mk, canonical_fp32_load]
     rw [address, angles i inside, read_fp]
     first
     | rw [cosine_read rest] <;> rfl
     | rw [sine_read rest] <;> rfl)

theorem trig_finite (sine : Bool) (i : Nat) :
    (AngleTrig.word sine (word i)).toRat?.isSome = Bool.true := by
  obtain ⟨q, h⟩ := finite i
  cases sine
  · exact cosine_word_finite h
  · exact sine_word_finite h

#axiomsClean table
#axiomsClean trig
#axiomsClean trig_finite

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FiniteAngleTable

